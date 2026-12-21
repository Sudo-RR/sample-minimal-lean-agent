-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import Lean
import Std.Time

/-! Data model ported from pi (`packages/ai/src/types.ts`, `packages/agent/src/types.ts`), MIT; see
THIRD-PARTY-LICENSES. JSON encodings follow pi's field names so event streams and transcripts are
recognizable to pi tooling. -/
namespace LeanAgent
open Lean

def obj := Json.mkObj

def field? (j : Json) (key : String) : Option Json := (j.getObjVal? key).toOption

def str (j : Json) (key : String) (fallback := "") : String :=
  (j.getObjValAs? String key).toOption.getD fallback

def require (r : Except String α) : IO α := IO.ofExcept <| r.mapError IO.userError

/-- Wall-clock milliseconds since the Unix epoch, as pi's `Date.now()`. -/
def nowMs : IO Nat := do
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat

/-- Optional object fields: `opt "k" v` contributes nothing when `v` is `none`. -/
def opt [ToJson α] (key : String) : Option α → List (String × Json)
  | some v => [(key, toJson v)]
  | none => []

/-! ## Content and messages -/

inductive Content where
  | text (text : String)
  /-- `signature` holds an Anthropic signature, or an opaque payload when `redacted`. -/
  | thinking (thinking : String) (signature : String := "") (redacted : Bool := false)
  | image (data : String) (mimeType : String)
  /-- `argumentsError` is set when the model's arguments were not a JSON object. -/
  | toolCall (id : String) (name : String) (arguments : Json) (argumentsError : Option String := none)
  deriving Inhabited, BEq

def Content.encode : Content → Json
  | .text t => obj [("type", toJson "text"), ("text", toJson t)]
  | .thinking t sig red => obj <| [("type", toJson "thinking"), ("thinking", toJson t)] ++
      (if sig.isEmpty then [] else [("thinkingSignature", toJson sig)]) ++
      (if red then [("redacted", toJson true)] else [])
  | .image data mime => obj [("type", toJson "image"), ("data", toJson data), ("mimeType", toJson mime)]
  | .toolCall id name args err => obj <|
      [("type", toJson "toolCall"), ("id", toJson id), ("name", toJson name), ("arguments", args)] ++
      opt "argumentsError" err

instance : ToJson Content := ⟨Content.encode⟩

/-- Text blocks joined with newlines, as pi's `contentText`. -/
def contentText (blocks : Array Content) (separator := "\n") : String :=
  separator.intercalate (blocks.filterMap fun | .text t => some t | _ => none).toList

/-- Catalog-derived cost in USD (pi's `Usage.cost`). -/
structure UsageCost where
  input : Float := 0
  output : Float := 0
  cacheRead : Float := 0
  cacheWrite : Float := 0
  total : Float := 0
  deriving Inhabited, BEq, Repr

structure Usage where
  /-- Prompt tokens not read from or written to the cache. -/
  input : Nat := 0
  output : Nat := 0
  cacheRead : Nat := 0
  cacheWrite : Nat := 0
  /-- Of `cacheWrite`, the tokens written with one-hour retention (Anthropic only). -/
  cacheWrite1h : Nat := 0
  /-- Reasoning tokens, a subset of `output`, when reported. -/
  reasoning : Option Nat := none
  totalTokens : Nat := 0
  cost : UsageCost := {}
  deriving Inhabited, BEq, Repr

private def floatJson (f : Float) : Json :=
  match JsonNumber.fromFloat? f with
  | .inr n => .num n
  | .inl _ => toJson 0

instance : ToJson Usage where
  toJson u := obj <| [("input", toJson u.input), ("output", toJson u.output), ("cacheRead", toJson u.cacheRead),
    ("cacheWrite", toJson u.cacheWrite)] ++ (if u.cacheWrite1h > 0 then [("cacheWrite1h", toJson u.cacheWrite1h)] else []) ++
    opt "reasoning" u.reasoning ++ [("totalTokens", toJson u.totalTokens),
    ("cost", obj [("input", floatJson u.cost.input), ("output", floatJson u.cost.output),
      ("cacheRead", floatJson u.cost.cacheRead), ("cacheWrite", floatJson u.cost.cacheWrite),
      ("total", floatJson u.cost.total)])]

inductive StopReason where
  | pending | stop | length | toolUse | error | aborted
  deriving Inhabited, BEq, Repr

def StopReason.toString : StopReason → String
  | .pending => "pending" | .stop => "stop" | .length => "length"
  | .toolUse => "toolUse" | .error => "error" | .aborted => "aborted"

instance : ToString StopReason := ⟨StopReason.toString⟩
instance : ToJson StopReason := ⟨fun r => toJson r.toString⟩

/-- A tool declaration as the model sees it. -/
structure Tool where
  name : String
  description : String
  parameters : Json
  deriving Inhabited

instance : ToJson Tool where
  toJson t := obj [("name", toJson t.name), ("description", toJson t.description), ("parameters", t.parameters)]

/-- pi's `declarationsEqual`: compare canonical serializations. -/
def Tool.sameDeclaration (a b : Tool) : Bool := (toJson a).compress == (toJson b).compress

structure SystemMessage where
  content : String := ""
  /-- Named prompt sections rendered after `content`; later messages replace them by name and
  `none` removes one. -/
  sections : Array (String × Option String) := #[]
  /-- Complete definitions of tools that become available at this point. -/
  toolsAdded : Array Tool := #[]
  /-- Names of tools that stop being available at this point. -/
  toolsRemoved : Array String := #[]
  timestamp : Nat := 0
  deriving Inhabited

structure AssistantMessage where
  content : Array Content := #[]
  api : String := "bedrock-converse-stream"
  provider : String := "amazon-bedrock"
  model : String := ""
  usage : Usage := {}
  stopReason : StopReason := .pending
  errorMessage : Option String := none
  rawStopReason : Option String := none
  /-- Thinking level the agent loop requested for this response. -/
  thinkingLevel : Option String := none
  timestamp : Nat := 0
  durationMs : Option Nat := none
  deriving Inhabited

def AssistantMessage.toolCalls (m : AssistantMessage) : Array Content :=
  m.content.filter fun | .toolCall .. => true | _ => false

/-- A tool call block from an assistant message. -/
structure ToolCallInfo where
  id : String
  name : String
  arguments : Json
  argumentsError : Option String := none
  deriving Inhabited

def AssistantMessage.toolCallInfos (m : AssistantMessage) : Array ToolCallInfo :=
  m.content.filterMap fun
    | .toolCall id name args err => some { id, name, arguments := args, argumentsError := err }
    | _ => none

structure ToolResultMessage where
  toolCallId : String
  toolName : String
  content : Array Content := #[]
  details : Json := obj []
  isError : Bool := false
  durationMs : Option Nat := none
  timestamp : Nat := 0
  deriving Inhabited

inductive Message where
  | system (m : SystemMessage)
  | user (content : Array Content) (timestamp : Nat := 0)
  | assistant (m : AssistantMessage)
  | toolResult (m : ToolResultMessage)
  deriving Inhabited

def Message.role : Message → String
  | .system .. => "system" | .user .. => "user" | .assistant .. => "assistant" | .toolResult .. => "toolResult"

instance : ToJson AssistantMessage where
  toJson m := obj <| [("role", toJson "assistant"), ("content", toJson m.content), ("api", toJson m.api),
    ("provider", toJson m.provider), ("model", toJson m.model), ("usage", toJson m.usage),
    ("stopReason", toJson m.stopReason)] ++ opt "errorMessage" m.errorMessage ++
    opt "rawStopReason" m.rawStopReason ++ opt "thinkingLevel" m.thinkingLevel ++
    [("timestamp", toJson m.timestamp)] ++ opt "durationMs" m.durationMs

instance : ToJson ToolResultMessage where
  toJson m := obj <| [("role", toJson "toolResult"), ("toolCallId", toJson m.toolCallId),
    ("toolName", toJson m.toolName), ("content", toJson m.content), ("details", m.details),
    ("isError", toJson m.isError)] ++ opt "durationMs" m.durationMs ++ [("timestamp", toJson m.timestamp)]

instance : ToJson Message where
  toJson
    | .system m => obj <| [("role", toJson "system"), ("content", toJson m.content)] ++
        -- `Json` objects are ordered by key, so the section order is also written as a list
        -- (`sectionOrder`, which pi ignores).
        (if m.sections.isEmpty then [] else [("sections", obj (m.sections.toList.map fun (k, v) =>
          (k, match v with | some s => toJson s | none => Json.null))),
          ("sectionOrder", toJson (m.sections.map (·.1)))]) ++
        (if m.toolsAdded.isEmpty then [] else [("toolsAdded", toJson m.toolsAdded)]) ++
        (if m.toolsRemoved.isEmpty then [] else
          [("toolsRemoved", toJson (m.toolsRemoved.map fun n => obj [("name", toJson n)]))]) ++
        [("timestamp", toJson m.timestamp)]
    | .user content ts => obj [("role", toJson "user"), ("content", toJson content), ("timestamp", toJson ts)]
    | .assistant m => toJson m
    | .toolResult m => toJson m

/-! ## Models and request options -/

/-- A price tier: rates for requests whose whole prompt exceeds `inputTokensAbove`. -/
structure CostTier where
  inputTokensAbove : Nat
  input : Float := 0
  output : Float := 0
  cacheRead : Float := 0
  cacheWrite : Float := 0
  deriving Inhabited, Repr

/-- USD per million tokens. -/
structure ModelCost where
  input : Float := 0
  output : Float := 0
  cacheRead : Float := 0
  cacheWrite : Float := 0
  tiers : Array CostTier := #[]
  deriving Inhabited, Repr

/-- A catalog model (pi's `Model`). -/
structure Model where
  id : String
  name : String := ""
  api : String := "bedrock-converse-stream"
  provider : String := "amazon-bedrock"
  /-- Request endpoint root. For Bedrock, empty uses the regional endpoint. -/
  baseUrl : String := ""
  reasoning : Bool := true
  /-- `text`, and `image` for vision models. -/
  input : Array String := #["text", "image"]
  cost : ModelCost := {}
  contextWindow : Nat := 200000
  /-- Maximum output tokens; sent for Claude models when the caller sets none. -/
  maxTokens : Nat := 32000
  /-- Provider value per pi thinking level; `null` marks a level unsupported. -/
  thinkingLevelMap : Json := .null
  /-- Per-API compatibility flags from the catalog. -/
  compat : Json := .null
  headers : Array (String × String) := #[]
  deriving Inhabited

def Model.compatFlag? (m : Model) (key : String) : Option Json := field? m.compat key

def Model.compatBool (m : Model) (key : String) (default : Bool) : Bool :=
  ((m.compatFlag? key).bind (·.getBool?.toOption)).getD default

def Model.compatString (m : Model) (key : String) : Option String :=
  (m.compatFlag? key).bind (·.getStr?.toOption)

/-- pi's `SimpleStreamOptions`, with the Bedrock options this port supports. -/
structure StreamOptions where
  maxTokens : Option Nat := none
  temperature : Option JsonNumber := none
  apiKey : Option String := none
  /-- Thinking level; `none` means off. -/
  reasoning : Option String := none
  toolChoice : Option String := none
  region : Option String := none
  profile : Option String := none
  bearerToken : Option String := none
  /-- `none`, `short`, or `long`; unset defers to `LEAN_AGENT_CACHE_RETENTION`, then `short`. -/
  cacheRetention : Option String := none
  /-- Session id, for provider prompt caching and session affinity. -/
  sessionId : Option String := none
  /-- Extra request headers, applied last. -/
  headers : Array (String × String) := #[]
  timeoutSeconds : Nat := 600
  deriving Inhabited

def thinkingLevels : List String := ["off", "minimal", "low", "medium", "high", "xhigh", "max"]

/-! ## Streaming protocol -/

/-- One assistant-message stream event (`text_delta`, `toolcall_end`, `done`, ...) with
the partial message it produced. -/
structure StreamEvent where
  type : String
  contentIndex : Option Nat := none
  delta : Option String := none
  /-- The partial message after this event (pi's `partial`). -/
  snapshot : AssistantMessage
  deriving Inhabited

instance : ToJson StreamEvent where
  toJson e := obj <| [("type", toJson e.type)] ++ opt "contentIndex" e.contentIndex ++ opt "delta" e.delta

/-- `IO.Ref` flag standing in for pi's `AbortSignal`. -/
abbrev AbortSignal := IO.Ref Bool

/-- Write `v` to a ref that another thread reads. On a ref shared between threads, `get` takes
the value out and puts it back, so a plain `set` that lands in between is overwritten and lost.
`modify` takes the value out first: the write waits for the reader and stays (checked in
`Tests.lean`). -/
def writeShared {α : Type} (r : IO.Ref α) (v : α) : IO Unit := r.modify fun _ => v

/-- Normalized transcript (leading system message carries the prompt and tools) to a final
assistant message. Must not throw: failures are encoded as `stopReason` `error` or `aborted`
with an `errorMessage`. Events are reported through the callback as they occur. -/
abbrev StreamFn := Model → Array Message → StreamOptions → AbortSignal → (StreamEvent → IO Unit) → IO AssistantMessage

/-! ## Agent tools and events -/

structure ToolResult where
  content : Array Content := #[]
  details : Json := obj []
  isError : Bool := false
  /-- Stop after this tool batch, if every result in the batch sets it. -/
  terminate : Bool := false
  deriving Inhabited

instance : ToJson ToolResult where
  toJson r := obj <| [("content", toJson r.content), ("details", r.details)] ++
    (if r.isError then [("isError", toJson true)] else []) ++
    (if r.terminate then [("terminate", toJson true)] else [])

inductive ToolExecutionMode where
  | sequential | parallel
  deriving Inhabited, BEq, Repr

structure AgentTool where
  tool : Tool
  label : String := ""
  /-- Compatibility shim applied to raw arguments before validation. -/
  prepareArguments : Option (Json → Json) := none
  executionMode : Option ToolExecutionMode := none
  /-- Throw on failure, or return `isError`; `onUpdate` streams partial results. -/
  execute : (toolCallId : String) → (args : Json) → AbortSignal → (onUpdate : ToolResult → IO Unit) → IO ToolResult

def AgentTool.name (t : AgentTool) : String := t.tool.name

inductive AgentEvent where
  | agentStart
  | agentEnd (messages : Array Message)
  | turnStart
  | turnEnd (message : Message) (toolResults : Array ToolResultMessage)
  | messageStart (message : Message)
  | messageUpdate (message : Message) (event : StreamEvent)
  | messageEnd (message : Message)
  | toolExecutionStart (toolCallId toolName : String) (args : Json)
  | toolExecutionUpdate (toolCallId toolName : String) (args : Json) (partialResult : ToolResult)
  | toolExecutionEnd (toolCallId toolName : String) (result : ToolResult) (isError : Bool) (durationMs : Option Nat)
  deriving Inhabited

def AgentEvent.type : AgentEvent → String
  | .agentStart => "agent_start" | .agentEnd .. => "agent_end" | .turnStart => "turn_start"
  | .turnEnd .. => "turn_end" | .messageStart .. => "message_start" | .messageUpdate .. => "message_update"
  | .messageEnd .. => "message_end" | .toolExecutionStart .. => "tool_execution_start"
  | .toolExecutionUpdate .. => "tool_execution_update" | .toolExecutionEnd .. => "tool_execution_end"

instance : ToJson AgentEvent where
  toJson e := obj <| [("type", toJson e.type)] ++ match e with
    | .agentStart | .turnStart => []
    | .agentEnd ms => [("messages", toJson ms)]
    | .turnEnd m rs => [("message", toJson m), ("toolResults", toJson rs)]
    | .messageStart m | .messageEnd m => [("message", toJson m)]
    | .messageUpdate m ev => [("message", toJson m), ("assistantMessageEvent", toJson ev)]
    | .toolExecutionStart id name args => [("toolCallId", toJson id), ("toolName", toJson name), ("args", args)]
    | .toolExecutionUpdate id name args r =>
      [("toolCallId", toJson id), ("toolName", toJson name), ("args", args), ("partialResult", toJson r)]
    | .toolExecutionEnd id name r err dur =>
      [("toolCallId", toJson id), ("toolName", toJson name), ("result", toJson r), ("isError", toJson err)] ++
        opt "durationMs" dur

end LeanAgent
