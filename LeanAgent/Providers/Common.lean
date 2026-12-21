-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Http
import LeanAgent.Catalog

/-! Shared pieces of the streaming providers, after pi's `packages/ai` utilities: the partial
assistant message with pi's stream events, tool-argument parsing, token estimation and output-cap
clamping (`simple-options.ts`), identity headers, and error formatting (`error-body.ts`). -/
namespace LeanAgent
open Lean

def leanAgentVersion : String := "0.2.0"

/-! ## Partial message and stream events -/

/-- The message being streamed, and the sink for its events. -/
structure Partial where
  ref : IO.Ref AssistantMessage
  onEvent : StreamEvent → IO Unit
  /-- Raw argument text per tool-call content index. -/
  args : IO.Ref (Array (Nat × String))

def Partial.new (model : Model) (onEvent : StreamEvent → IO Unit) : IO Partial := do
  let msg : AssistantMessage := { api := model.api, provider := model.provider, model := model.id, timestamp := ← nowMs }
  return { ref := ← IO.mkRef msg, onEvent, args := ← IO.mkRef #[] }

def Partial.emit (p : Partial) (type : String) (index : Option Nat := none) (delta : Option String := none) : IO Unit := do
  p.onEvent { type, contentIndex := index, delta, snapshot := ← p.ref.get }

/-- Append a block and emit its `*_start` event; returns its content index. -/
def Partial.open (p : Partial) (block : Content) : IO Nat := do
  let i ← p.ref.modifyGet fun m => (m.content.size, { m with content := m.content.push block })
  let kind := match block with | .text .. => "text" | .thinking .. => "thinking" | _ => "toolcall"
  p.emit s!"{kind}_start" (some i)
  return i

def Partial.modifyBlock (p : Partial) (i : Nat) (f : Content → Content) : IO Unit :=
  p.ref.modify fun m => { m with content := m.content.modify i f }

def Partial.appendText (p : Partial) (i : Nat) (delta : String) : IO Unit := do
  p.modifyBlock i fun | .text t => .text (t ++ delta) | b => b
  p.emit "text_delta" (some i) (some delta)

def Partial.appendThinking (p : Partial) (i : Nat) (delta : String) : IO Unit := do
  p.modifyBlock i fun | .thinking t s r => .thinking (t ++ delta) s r | b => b
  p.emit "thinking_delta" (some i) (some delta)

def Partial.appendArgs (p : Partial) (i : Nat) (delta : String) : IO Unit := do
  p.args.modify fun xs => match xs.findIdx? (·.1 == i) with
    | some k => xs.modify k fun (j, s) => (j, s ++ delta)
    | none => xs.push (i, delta)
  p.emit "toolcall_delta" (some i) (some delta)

def Partial.rawArgs (p : Partial) (i : Nat) : IO String := do
  return (((← p.args.get).find? (·.1 == i)).map (·.2)).getD ""

/-- pi's `parseToolCallArguments`: blank is `{}`; a non-object or invalid text sets `argumentsError`. -/
def parseToolArguments (text : String) : Json × Option String :=
  if text.trimAscii.isEmpty then (obj [], none)
  else match Json.parse text with
    | .ok (.obj kvs) => (.obj kvs, none)
    | .ok _ => (obj [], some s!"Tool arguments must be a JSON object\n\nReceived arguments:\n{text}")
    | .error e => (obj [], some s!"{e}\n\nReceived arguments:\n{text}")

/-- Close every open block in content order with its `*_end` event, parsing tool arguments. -/
def Partial.finishBlocks (p : Partial) (fromIndex : Nat := 0) : IO Unit := do
  let n := (← p.ref.get).content.size
  for i in [fromIndex:n] do
    match (← p.ref.get).content[i]! with
    | .text .. => p.emit "text_end" (some i)
    | .thinking .. => p.emit "thinking_end" (some i)
    | .toolCall id name _ _ =>
      let (args, err) := parseToolArguments (← p.rawArgs i)
      p.modifyBlock i fun _ => .toolCall id name args err
      p.emit "toolcall_end" (some i)
    | _ => pure ()

/-! ## Request preparation -/

/-- Characters per estimated token, as pi's `estimate.ts`. -/
def estimateTokens (chars : Nat) : Nat := (chars * 10 + 34) / 35

/-- pi's per-message token estimate (`ceil(chars / 3.5)`, images as 4800 characters). -/
def Message.estimatedTokens : Message → Nat
  | .system s => estimateTokens (s.content.length + (toJson s.toolsAdded).compress.length)
  | .user content _ => estimateTokens (content.foldl (fun n c => n + match c with
      | .text t => t.length | .image .. => 4800 | _ => 0) 0)
  | .assistant a => estimateTokens (a.content.foldl (fun n c => n + match c with
      | .text t => t.length | .thinking t _ _ => t.length
      | .toolCall _ name args _ => name.length + args.compress.length | _ => 0) 0)
  | .toolResult r => estimateTokens (r.content.foldl (fun n c => n + match c with
      | .text t => t.length | .image .. => 4800 | _ => 0) 0)

/-- pi's `estimateContextTokens`: the last successful response's reported usage, plus estimates
for later messages; otherwise estimates for everything. -/
def estimateContextTokens (messages : Array Message) : Nat := Id.run do
  let mut anchor : Option (Nat × Nat) := none
  for (m, i) in messages.zipIdx do
    if let .assistant a := m then
      let used := if a.usage.totalTokens > 0 then a.usage.totalTokens
        else a.usage.input + a.usage.output + a.usage.cacheRead + a.usage.cacheWrite
      if a.stopReason != .error && a.stopReason != .aborted && used > 0 then anchor := some (i, used)
  let sumFrom (xs : Array Message) : Nat := xs.foldl (fun acc m => acc + m.estimatedTokens) 0
  return match anchor with
    | some (i, used) => used + sumFrom (messages.extract (i + 1) messages.size)
    | none => sumFrom messages

/-- pi's `clampMaxTokensToContext`: keep a safety margin of the context window free. -/
def clampMaxTokens (model : Model) (messages : Array Message) (maxTokens : Nat) : Nat :=
  if model.contextWindow == 0 then max 1 maxTokens
  else
    let input := estimateContextTokens messages
    let margin := max 4096 ((input * 15 + 99) / 100)
    let room : Int := model.contextWindow - input - margin
    let room := if room < 32768 then min 32768 ((model.contextWindow : Int) - input - 4096) else room
    min maxTokens (max 1 room.toNat)

/-- Cache retention: the option, else `LEAN_AGENT_CACHE_RETENTION=long`, else `short`. -/
def cacheRetention (opts : StreamOptions) : IO String := do
  if let some r := opts.cacheRetention then return r
  return if (← IO.getEnv "LEAN_AGENT_CACHE_RETENTION") == some "long" then "long" else "short"

def userAgent : IO String := do
  let os := ((← (try some <$> IO.Process.output { cmd := "uname", args := #["-s"] } catch _ => pure none)).map
    (·.stdout.trimAscii.toString.toLower)).getD "unknown"
  return s!"lean-agent/{leanAgentVersion} ({os}; lean/{Lean.versionString})"

/-- Headers, later entries replacing earlier ones case-insensitively. -/
def mergeHeaders (layers : List (Array (String × String))) : Array (String × String) :=
  layers.foldl (init := #[]) fun acc layer => layer.foldl (init := acc) fun acc (k, v) =>
    (acc.filter (·.1.toLower != k.toLower)).push (k, v)

/-- pi's `formatProviderError` for HTTP failures: `<status>: <inner error JSON>` when the body has
an `error` object, `<status> "<message>"` for a string error, else the body text. -/
def formatHttpError (status : Nat) (body : String) (pref : Option String := none) : String :=
  let shown := match Json.parse body with
    | .ok j => match field? j "error" with
      | some (.str s) => s!"{status} {(toJson s).compress}"
      | some e => s!"{status}: {e.compress}"
      | none => if body.trimAscii.isEmpty then s!"{status} status code (no body)" else s!"{status}: {body.trimAscii}"
    | .error _ => if body.trimAscii.isEmpty then s!"{status} status code (no body)" else s!"{status} {body.trimAscii}"
  let shown := if shown.length > 4000 then (shown.take 4000).toString ++ s!"... [truncated {shown.length - 4000} chars]" else shown
  match pref with
  | some p => s!"{p} ({status}): " ++ (((shown.dropPrefix? s!"{status}: ").map (·.toString)) <|>
      ((shown.dropPrefix? s!"{status} ").map (·.toString)) |>.getD shown)
  | none => shown

/-- Run a provider body that streams into `p` and throws on failure; failures become an `error`
(or `aborted`) message with the partial content kept, as pi's adapters do. -/
def runProvider (model : Model) (p : Partial) (signal : AbortSignal) (body : IO Unit) : IO AssistantMessage := do
  let started ← IO.monoMsNow
  try
    body
    if ← signal.get then throw <| IO.userError "Request was aborted"
    let m ← p.ref.get
    if m.stopReason == .error || m.stopReason == .aborted then
      throw <| IO.userError (m.errorMessage.getD "An unknown error occurred")
    let m := { m with usage := calculateCost model m.usage, durationMs := some ((← IO.monoMsNow) - started) }
    p.ref.set m
    p.onEvent { type := "done", snapshot := m }
    return m
  catch e =>
    let aborted ← signal.get
    let m ← p.ref.get
    let m := { m with stopReason := if aborted then .aborted else .error, errorMessage := some (toString e),
                      usage := calculateCost model m.usage, durationMs := some ((← IO.monoMsNow) - started) }
    p.ref.set m
    p.onEvent { type := "error", snapshot := m }
    return m

/-- POST and dispatch each SSE event's JSON data to `handle`; `[DONE]` ends the stream. HTTP
errors throw with pi's formatting. -/
def streamSse (url : String) (headers : Array (String × String)) (body : Json) (timeoutSeconds : Nat)
    (signal : AbortSignal) (handle : String → Json → IO Unit) (errorPrefix : Option String := none)
    (onStart : IO Unit := pure ()) (formatError : Option (Nat → String → String) := none)
    (rawErrorEvents := false) (checkErrorField := true) : IO Unit := do
  let parser ← IO.mkRef ({} : SseParser)
  let done ← IO.mkRef false
  let started ← IO.mkRef false
  let failure ← IO.mkRef (none : Option IO.Error)
  let dispatch (ev : SseEvent) : IO Unit := do
    if ← done.get then return
    if ev.data == "[DONE]" then done.set true; return
    if ev.data.isEmpty then return
    if rawErrorEvents && ev.event == "error" then throw <| IO.userError ev.data
    match Json.parse ev.data with
    | .error _ => throw <| IO.userError "Error reading response: malformed server-sent event JSON."
    | .ok j =>
      if ev.event == "error" then
        throw <| IO.userError (((field? j "error").bind fun e => (e.getObjValAs? String "message").toOption) |>.getD
          ((j.getObjValAs? String "message").toOption.getD j.compress))
      if let some e := field? j "error" then
        if checkErrorField && e != .null then
          throw <| IO.userError ((e.getObjValAs? String "message").toOption.getD (match e with | .str s => s | _ => e.compress))
      handle ev.event j
  let result ← curlStream url headers body timeoutSeconds signal fun line => do
    if (← failure.get).isSome then return
    unless ← started.get do
      started.set true
      onStart
    let (p', ev) := (← parser.get).feed line
    parser.set p'
    if let some ev := ev then
      try dispatch ev catch e => failure.set (some e)
  -- Flush an event left pending at EOF.
  if (← failure.get).isNone then
    let (_, ev) := (← parser.get).feed ""
    if let some ev := ev then
      try dispatch ev catch e => failure.set (some e)
  if let some e ← failure.get then throw e
  if result.aborted then throw <| IO.userError "Request was aborted"
  if let some t := result.transportError then
    throw <| IO.userError (if (t.splitOn "curl 28").length > 1 then "Request timed out." else s!"Connection error.: {t}")
  if result.status == 0 || result.status ≥ 300 then
    throw <| IO.userError (match formatError with
      | some f => f result.status result.errorBody
      | none => formatHttpError result.status result.errorBody errorPrefix)

/-! ## Identifiers -/

/-- UTF-16 code units of a string, as JavaScript iterates it. -/
def utf16Units (s : String) : List Nat :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 0x10000 then [n] else
      let v := n - 0x10000
      [0xD800 + v / 1024, 0xDC00 + v % 1024]

private def base36 (n : UInt32) : String := Id.run do
  if n == 0 then return "0"
  let digits := "0123456789abcdefghijklmnopqrstuvwxyz".toList.toArray
  let mut v := n.toNat
  let mut out : List Char := []
  while v > 0 do
    out := digits[v % 36]! :: out
    v := v / 36
  return String.ofList out

/-- pi's `shortHash` (cyrb53-style, 32-bit wrapping multiplies). -/
def shortHash (s : String) : String := Id.run do
  let mut h1 : UInt32 := 0xdeadbeef
  let mut h2 : UInt32 := 0x41c6ce57
  let m1 : UInt32 := 2654435761
  let m2 : UInt32 := 1597334677
  let m3 : UInt32 := 2246822507
  let m4 : UInt32 := 3266489909
  for ch in utf16Units s do
    h1 := (h1 ^^^ ch.toUInt32) * m1
    h2 := (h2 ^^^ ch.toUInt32) * m2
  let h1' : UInt32 := ((h1 ^^^ (h1 >>> 16)) * m3) ^^^ ((h2 ^^^ (h2 >>> 13)) * m4)
  let h2' : UInt32 := ((h2 ^^^ (h2 >>> 16)) * m3) ^^^ ((h1' ^^^ (h1' >>> 13)) * m4)
  return base36 h2' ++ base36 h1'

/-- Characters outside `[a-zA-Z0-9_-]` become `_`. -/
def sanitizeIdPart (s : String) : String := s.map fun c => if c.isAlphanum || c == '_' || c == '-' then c else '_'

/-- The API key for a request, or pi's error. A caller `authorization` header stands in for a key. -/
def requireApiKey (model : Model) (opts : StreamOptions) : Except String String :=
  match opts.apiKey with
  | some k => if k.isEmpty then fallback else .ok k
  | none => fallback
where
  fallback := if opts.headers.any (fun (k, v) => (k.toLower == "authorization" || k.toLower == "cf-aig-authorization") &&
      !v.trimAscii.isEmpty) then .ok "unused" else .error s!"No API key for provider: {model.provider}"

/-- Join a base URL and a path without doubling the slash. -/
def joinUrl (base path : String) : String := (base.dropEndWhile (· == '/')).toString ++ path

end LeanAgent
