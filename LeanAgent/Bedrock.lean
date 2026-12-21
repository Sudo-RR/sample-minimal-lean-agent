-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Transcript
import LeanAgent.Http

/-! Amazon Bedrock Converse provider, ported from pi
(`packages/ai/src/api/bedrock-converse-stream.ts` and `transform-messages.ts`), MIT; see
THIRD-PARTY-LICENSES.

Differences from pi: requests use the non-streaming Converse API, and the stream events are
synthesized from the complete response. SigV4 signing and credential resolution are delegated to
the AWS CLI, which supports the same sources as the AWS SDK (static keys, SSO, `credential_process`,
assumed roles); bearer-token requests use curl. -/
namespace LeanAgent
open Lean

/-! ## Model matching -/

/-- pi's `getModelMatchCandidates`: lowercase forms, also with `[\s_.:]+` runs as `-`. -/
def matchCandidates (model : Model) : List String :=
  let dashed (s : String) : String := Id.run do
    let mut out := ""
    let mut inRun := false
    for c in s.toList do
      if c.isWhitespace || c == '_' || c == '.' || c == ':' then
        unless inRun do out := out.push '-'
        inRun := true
      else
        out := out.push c
        inRun := false
    return out
  (if model.name.isEmpty then [model.id] else [model.id, model.name]).flatMap fun v =>
    let lower := v.toLower
    [lower, dashed lower]

private def includes (s part : String) : Bool := (s.splitOn part).length > 1

private def anyCandidate (model : Model) (parts : List String) : Bool :=
  (matchCandidates model).any fun s => parts.any (includes s ·)

def isAnthropicClaude (model : Model) : Bool :=
  let id := model.id.toLower
  let name := model.name.toLower
  includes id "anthropic.claude" || includes id "anthropic/claude" || includes name "claude"

def supportsAdaptiveThinking (model : Model) : Bool :=
  anyCandidate model ["opus-4-6", "opus-4-7", "opus-4-8", "opus-5", "sonnet-4-6", "sonnet-5", "haiku-5", "fable-5"]

def supportsNativeXhighEffort (model : Model) : Bool :=
  anyCandidate model ["opus-4-7", "opus-4-8", "opus-5", "sonnet-5", "haiku-5", "fable-5"]

def supportsThinkingBlockBinding (model : Model) : Bool := supportsNativeXhighEffort model

/-- Claude 5, Claude 4.x, 3.7 Sonnet, and 3.5 Haiku; `AWS_BEDROCK_FORCE_CACHE=1` forces it
for application inference profiles whose ARNs name no model. -/
def supportsPromptCaching (model : Model) (forceCache : Bool) : Bool :=
  if !anyCandidate model ["claude"] then forceCache
  else anyCandidate model ["fable-5", "opus-5", "sonnet-5", "haiku-5", "-4-", "claude-3-7-sonnet", "claude-3-5-haiku"]


/-! ## Request conversion -/

def emptyTextPlaceholder := "<empty>"
def redactedThinkingPlaceholder := "[Reasoning redacted]"
def errorToolImagePlaceholder := "(image attached after the tool results)"

private def nonBlankText (s : String) : Option Json :=
  if s.trimAscii.toString.isEmpty then none else some (obj [("text", toJson s)])

private def imageFormat : String → Except String String
  | "image/jpeg" | "image/jpg" => pure "jpeg"
  | "image/png" => pure "png"
  | "image/gif" => pure "gif"
  | "image/webp" => pure "webp"
  | mime => throw s!"Unknown image type: {mime}"

/-- Blobs travel as base64 in both the AWS CLI's JSON input and Bedrock's REST JSON protocol. -/
private def imageBlock (data mime : String) : Except String Json := do
  return obj [("image", obj [("format", toJson (← imageFormat mime)), ("source", obj [("bytes", toJson data)])])]

/-- Bedrock rejects empty object keys in tool inputs. -/
partial def sanitizeDocument : Json → Json
  | .arr xs => .arr (xs.map sanitizeDocument)
  | .obj kvs => obj (kvs.toList.filterMap fun (k, v) => if k.isEmpty then none else some (k, sanitizeDocument v))
  | v => v

def cachePoint (retention : String) : Json :=
  obj [("cachePoint", obj <| [("type", toJson "default")] ++ (if retention == "long" then [("ttl", toJson "1h")] else []))]

private def toolResultContent (content : Array Content) : Except String (Array Json) := do
  let mut out := #[]
  for c in content do
    match c with
    | .image data mime => out := out.push (← imageBlock data mime)
    | .text t => if let some b := nonBlankText t then out := out.push b
    | _ => pure ()
  return if out.isEmpty then #[obj [("text", toJson emptyTextPlaceholder)]] else out

/-- Claude rejects non-text content in error tool results, so each image run becomes a
placeholder and the images follow the turn's results under a caption. -/
private def splitErrorImages (r : ToolResultMessage) : Array Content × Array Content := Id.run do
  let mut kept := #[]
  let mut images := #[]
  let mut inRun := false
  for c in r.content do
    match c with
    | .image .. =>
      images := images.push c
      unless inRun do kept := kept.push (.text errorToolImagePlaceholder)
      inRun := true
    | other =>
      kept := kept.push other
      inRun := false
  return (kept, images)

/-- Converse messages from a collapsed transcript (pi's `convertMessages`). -/
def convertMessages (messages : Array Message) (model : Model) (retention : String) (caching : Bool) :
    Except String (Array Json) := do
  let claude := isAnthropicClaude model
  let msgs := transformMessages (if messages[0]?.map (·.role) == some "system" then messages.extract 1 messages.size else messages) model normalizeToolCallId
  let mut result : Array Json := #[]
  let mut i := 0
  while i < msgs.size do
    match msgs[i]! with
    | .user content _ =>
      let mut blocks := #[]
      for c in content do
        match c with
        | .text t => if let some b := nonBlankText t then blocks := blocks.push b
        | .image data mime => blocks := blocks.push (← imageBlock data mime)
        | _ => pure ()
      if blocks.isEmpty then blocks := #[obj [("text", toJson emptyTextPlaceholder)]]
      result := result.push (obj [("role", toJson "user"), ("content", toJson blocks)])
      i := i + 1
    | .assistant a =>
      let mut blocks := #[]
      for c in a.content do
        match c with
        | .text t => if let some b := nonBlankText t then blocks := blocks.push b
        | .toolCall id name args _ =>
          blocks := blocks.push (obj [("toolUse", obj [("toolUseId", toJson id), ("name", toJson name),
            ("input", sanitizeDocument args)])])
        | .thinking t sig red =>
          if red then
            unless sig.isEmpty do
              blocks := blocks.push (obj [("reasoningContent", obj [("redactedContent", toJson sig)])])
          else if t.trimAscii.toString.isEmpty then pure ()
          -- Only Claude accepts signatures; an unsigned Claude block replays as text.
          else if claude then
            if sig.trimAscii.toString.isEmpty then blocks := blocks.push (obj [("text", toJson t)])
            else blocks := blocks.push (obj [("reasoningContent", obj [("reasoningText",
              obj [("text", toJson t), ("signature", toJson sig)])])])
          else blocks := blocks.push (obj [("reasoningContent", obj [("reasoningText", obj [("text", toJson t)])])])
        | _ => pure ()
      unless blocks.isEmpty do
        result := result.push (obj [("role", toJson "assistant"), ("content", toJson blocks)])
      i := i + 1
    | .toolResult _ =>
      -- Bedrock requires all consecutive tool results in one user message.
      let mut results := #[]
      let mut trailing := #[]
      while h : i < msgs.size do
        let .toolResult r := msgs[i] | break
        let (content, images) := if claude && r.isError then splitErrorImages r else (r.content, #[])
        results := results.push (obj [("toolResult", obj [("toolUseId", toJson r.toolCallId),
          ("content", toJson (← toolResultContent content)),
          ("status", toJson (if r.isError then "error" else "success"))])])
        unless images.isEmpty do
          trailing := trailing.push (obj [("text", toJson
            s!"Images from the error result of tool call {r.toolCallId} ({r.toolName}):")])
          for img in images do
            if let .image data mime := img then trailing := trailing.push (← imageBlock data mime)
        i := i + 1
      result := result.push (obj [("role", toJson "user"), ("content", toJson (results ++ trailing))])
    | .system _ => i := i + 1
  -- Cache the conversation prefix at the last user message.
  if caching && retention != "none" then
    if let some last := result.back? then
      if str last "role" == "user" then
        let content := ((field? last "content").bind (·.getArr?.toOption)).getD #[]
        result := result.pop.push (obj [("role", toJson "user"), ("content", toJson (content.push (cachePoint retention)))])
  return result

def toolConfig (tools : Array Tool) (toolChoice : Option String) : Option Json :=
  if tools.isEmpty || toolChoice == some "none" then none
  else
    let specs := tools.map fun t => obj [("toolSpec", obj [("name", toJson t.name),
      ("description", toJson t.description), ("inputSchema", obj [("json", t.parameters)])])]
    let choice := match toolChoice with
      | some "auto" => [("toolChoice", obj [("auto", obj [])])]
      | some "any" => [("toolChoice", obj [("any", obj [])])]
      | _ => []
    some (obj <| [("tools", toJson specs)] ++ choice)

def thinkingBindingBeta := "thinking-binding-controls-2026-08-01"

def effortFor (model : Model) (level : String) : String :=
  if level == "xhigh" && supportsNativeXhighEffort model then "xhigh"
  else match level with
    | "minimal" | "low" => "low"
    | "medium" => "medium"
    | _ => "high"

/-- Thinking settings (pi's `buildAdditionalModelRequestFields`). -/
def additionalModelRequestFields (model : Model) (level : Option String) (maxTokens : Option Nat)
    (govCloud : Bool) : Option Json := do
  let level ← level
  guard model.reasoning
  let candidates := matchCandidates model
  if isAnthropicClaude model then
    let display := if govCloud then [] else [("display", toJson "summarized")]
    if supportsAdaptiveThinking model then
      let binding := !govCloud && supportsThinkingBlockBinding model
      return obj <| [("thinking", obj <| [("type", toJson "adaptive")] ++ display ++
          (if binding then [("block_binding", obj [("prefix_mismatch_behavior", toJson "drop_block")])] else [])),
        ("output_config", obj [("effort", toJson (effortFor model level))])] ++
        (if binding then [("anthropic_beta", toJson #[thinkingBindingBeta])] else [])
    let budgets : List (String × Nat) :=
      [("minimal", 1024), ("low", 2048), ("medium", 8192), ("high", 16384), ("xhigh", 16384), ("max", 16384)]
    let budget := ((budgets.lookup level).getD 16384)
    -- Leave room for the answer, as pi does when it clamps the budget to the output cap.
    let budget := match maxTokens with
      | some cap => min budget (cap - 1024)
      | none => budget
    return obj [("thinking", obj <| [("type", toJson "enabled"), ("budget_tokens", toJson budget)] ++ display),
      ("anthropic_beta", toJson #["interleaved-thinking-2025-05-14"])]
  if candidates.any (includes · "gpt-oss") then
    let effort := if level == "minimal" || level == "low" then "low" else if level == "medium" then "medium" else "high"
    return obj [("reasoning_effort", toJson effort)]
  if candidates.any (includes · "gpt-") then
    let effort := if level == "minimal" then "low" else level
    return obj [("reasoning", obj [("effort", toJson effort)])]
  none

/-! ## Auth and region resolution -/

inductive BedrockAuth where
  /-- `Authorization: Bearer` with a Bedrock API key. -/
  | bearer (token : String)
  /-- SigV4 through the AWS CLI's credential chain. -/
  | sigv4
  /-- Unsigned requests, for proxies that authenticate themselves. -/
  | skip
  deriving BEq, Repr

structure BedrockTarget where
  auth : BedrockAuth
  /-- `none` lets the AWS CLI use the profile's region. -/
  region : Option String
  /-- Passed as `--profile`; only a profile configured explicitly through options. -/
  profile : Option String
  endpoint : Option String
  deriving BEq, Repr

/-- Whether `s` has the shape of an AWS region name: lower-case letters, digits, and hyphens. A
region becomes part of a host name, so nothing else may pass. -/
def isRegionName (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c.isLower || c.isDigit || c == '-'

/-- Region of a standard Bedrock runtime endpoint URL. -/
def standardEndpointRegion (baseUrl : String) : Option String := do
  let rest ← (baseUrl.dropPrefix? "https://").map (·.toString)
  let host := ((rest.splitOn "/").head?.getD "").toLower
  let host := ((host.dropSuffix? ".amazonaws.com.cn") <|> (host.dropSuffix? ".amazonaws.com")).map (·.toString)
  let host ← host
  let region ← ((host.dropPrefix? "bedrock-runtime-fips.") <|> (host.dropPrefix? "bedrock-runtime.")).map (·.toString)
  if isRegionName region then some region else none

/-- Region embedded in an inference profile ARN, `arn:aws[-partition]:bedrock:REGION:...`. A
field that is not a region name is ignored: a model id can come from the stored catalog, and the
region chooses the host that a request, with its credentials, goes to. -/
def arnRegion (modelId : String) : Option String :=
  match modelId.splitOn ":" with
  | "arn" :: partition :: "bedrock" :: region :: _ =>
    if partition.startsWith "aws" && isRegionName region then some region else none
  | _ => none

/-- pi's resolution order. Auth: `AWS_BEDROCK_SKIP_AUTH=1`, else a bearer token from options,
the API key, or `AWS_BEARER_TOKEN_BEDROCK`, else SigV4. Region: the ARN's, then options,
`AWS_REGION`, `AWS_DEFAULT_REGION`, then a pinned endpoint's, then `us-east-1` unless an
ambient `AWS_PROFILE` supplies one. Without an explicit profile, the CLI's default chain
prefers environment keys over `AWS_PROFILE`, as pi does. -/
def resolveBedrockTarget (model : Model) (opts : StreamOptions) (env : String → Option String) : BedrockTarget :=
  let env' (k : String) := (env k).filter (!·.isEmpty)
  let ambientProfile := (env' "AWS_PROFILE").isSome
  let configuredRegion := opts.region <|> env' "AWS_REGION" <|> env' "AWS_DEFAULT_REGION"
  let endpointRegion := standardEndpointRegion model.baseUrl
  let explicitEndpoint := !model.baseUrl.isEmpty &&
    (endpointRegion.isNone || (configuredRegion.isNone && !ambientProfile))
  let region := arnRegion model.id <|> configuredRegion <|>
    (if explicitEndpoint then endpointRegion else none) <|> (if ambientProfile then none else some "us-east-1")
  let auth := if env' "AWS_BEDROCK_SKIP_AUTH" == some "1" then .skip
    else match opts.bearerToken <|> opts.apiKey <|> env' "AWS_BEARER_TOKEN_BEDROCK" with
      | some token => .bearer token
      | none => .sigv4
  { auth, region, profile := opts.profile, endpoint := if explicitEndpoint then some model.baseUrl else none }

def isGovCloud (model : Model) (region : Option String) : Bool :=
  (region.map (·.toLower.startsWith "us-gov-")).getD false ||
    model.id.toLower.startsWith "us-gov." || model.id.toLower.startsWith "arn:aws-us-gov:"

/-! ## Request body -/

/-- The Converse request for a transcript. `modelId` is included for the AWS CLI; the REST
path carries it in the URL instead. -/
def converseRequest (model : Model) (messages : Array Message) (opts : StreamOptions)
    (target : BedrockTarget) (env : String → Option String) : Except String Json := do
  let collapsed := collapseSystemMessages messages
  let retention := opts.cacheRetention.getD (if env "LEAN_AGENT_CACHE_RETENTION" == some "long" then "long" else "short")
  let caching := supportsPromptCaching model (env "AWS_BEDROCK_FORCE_CACHE" == some "1")
  let prompt := match collapsed[0]? with
    | some (.system s) => s.content
    | _ => ""
  let maxTokens := opts.maxTokens <|> (if isAnthropicClaude model then some model.maxTokens else none)
  let system := if prompt.isEmpty then [] else
    [("system", toJson (#[obj [("text", toJson prompt)]] ++
      (if caching && retention != "none" then #[cachePoint retention] else #[])))]
  let inference := opt "maxTokens" maxTokens ++ opt "temperature" opts.temperature
  let fields := additionalModelRequestFields model opts.reasoning maxTokens (isGovCloud model target.region)
  return obj <| [("modelId", toJson model.id), ("messages", toJson (← convertMessages collapsed model retention caching))] ++
    system ++ (if inference.isEmpty then [] else [("inferenceConfig", obj inference)]) ++
    opt "toolConfig" (toolConfig (currentTools collapsed) opts.toolChoice) ++
    opt "additionalModelRequestFields" fields

/-! ## Response conversion -/

def mapStopReason : Option String → StopReason × Option String
  | some "end_turn" | some "stop_sequence" => (.stop, none)
  | some "max_tokens" | some "model_context_window_exceeded" => (.length, none)
  | some "tool_use" => (.toolUse, none)
  | some r => (.error, some s!"Provider stopped with: {r}")
  | none => (.error, none)

/-- Content blocks of a Converse response, in pi's representation. -/
def responseContent (blocks : Array Json) : Array Content :=
  blocks.filterMap fun b =>
    if let some t := (b.getObjValAs? String "text").toOption then some (.text t)
    else if let some u := field? b "toolUse" then
      let input := (field? u "input").getD (obj [])
      let err := match input with
        | .obj _ => none
        | other => some s!"Expected a JSON object, got: {other.compress}"
      some (.toolCall (str u "toolUseId") (str u "name") (if err.isSome then obj [] else input) err)
    else if let some r := field? b "reasoningContent" then
      if let some rt := field? r "reasoningText" then some (.thinking (str rt "text") (str rt "signature") false)
      else if let some redacted := (r.getObjValAs? String "redactedContent").toOption then
        some (.thinking redactedThinkingPlaceholder redacted true)
      else none
    else none

def responseUsage (raw : Json) : Usage :=
  let u := (field? raw "usage").getD (obj [])
  let n (k : String) := (u.getObjValAs? Nat k).toOption.getD 0
  { input := n "inputTokens", output := n "outputTokens", cacheRead := n "cacheReadInputTokens",
    cacheWrite := n "cacheWriteInputTokens",
    totalTokens := if n "totalTokens" > 0 then n "totalTokens" else n "inputTokens" + n "outputTokens" }

/-- Replay a complete response as pi's stream protocol: `start`, per-block start/delta/end, then
`done`, or `error` for a failed stop. -/
def emitResponseEvents (final : AssistantMessage) (onEvent : StreamEvent → IO Unit) : IO Unit := do
  let mut snapshot := { final with content := #[], stopReason := .pending, errorMessage := none }
  onEvent { type := "start", snapshot }
  for block in final.content do
    let i := snapshot.content.size
    let (kind, empty, delta) := match block with
      | .text t => ("text", Content.text "", t)
      | .thinking t sig red => ("thinking", Content.thinking "" sig red, t)
      | .toolCall id name args err => ("toolcall", Content.toolCall id name (obj []) err, args.compress)
      | other => ("text", other, "")
    snapshot := { snapshot with content := snapshot.content.push empty }
    onEvent { type := s!"{kind}_start", contentIndex := some i, snapshot }
    snapshot := { snapshot with content := snapshot.content.set! i block }
    onEvent { type := s!"{kind}_delta", contentIndex := some i, delta := some delta, snapshot }
    onEvent { type := s!"{kind}_end", contentIndex := some i, snapshot }
  let failed := final.stopReason == .error || final.stopReason == .aborted
  onEvent { type := if failed then "error" else "done", snapshot := final }

def assistantFromResponse (model : Model) (raw : Json) (timestamp : Nat) : AssistantMessage :=
  let blocks := ((field? raw "output").bind (field? · "message") |>.bind (field? · "content")
    |>.bind (·.getArr?.toOption)).getD #[]
  let rawStop := (raw.getObjValAs? String "stopReason").toOption
  let (stopReason, errorMessage) := mapStopReason rawStop
  { content := responseContent blocks, api := model.api, provider := model.provider, model := model.id,
    usage := responseUsage raw, stopReason, errorMessage, rawStopReason := rawStop, timestamp }

/-! ## Transport -/

/-- Percent-encode a path segment (model IDs contain `:`, and ARNs `/`). -/
def percentEncode (s : String) : String :=
  s.toUTF8.foldl (init := "") fun acc b =>
    let c := Char.ofNat b.toNat
    if c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~' then acc.push c
    else
      let hex := "0123456789ABCDEF".toList
      (acc.push '%').push hex[b.toNat / 16]! |>.push hex[b.toNat % 16]!

private def withoutModelId (body : Json) : Json :=
  match body with
  | .obj kvs => obj (kvs.toList.filter (·.1 != "modelId"))
  | other => other

private def regionFromProfile : IO (Option String) := do
  try
    let out ← IO.Process.output { cmd := "aws", args := #["configure", "get", "region"] }
    let r := out.stdout.trimAscii.toString
    return if out.exitCode == 0 && !r.isEmpty then some r else none
  catch _ => return none

/-- SigV4 or unsigned: the AWS CLI resolves credentials, signs, and sends the request. -/
def converseViaCli (target : BedrockTarget) (body : Json) (timeoutSeconds : Nat) (signal : AbortSignal) : IO Json :=
  IO.FS.withTempFile fun handle path => do
    handle.putStr body.compress
    handle.flush
    let args := #["bedrock-runtime", "converse", "--cli-input-json", "file://" ++ path.toString,
        "--output", "json", "--no-cli-pager", "--cli-read-timeout", toString timeoutSeconds,
        "--cli-connect-timeout", "15"] ++
      (target.profile.map (#["--profile", ·])).getD #[] ++
      (target.region.map (#["--region", ·])).getD #[] ++
      (target.endpoint.map (#["--endpoint-url", ·])).getD #[] ++
      (if target.auth == .skip then #["--no-sign-request"] else #[])
    let out ← runAbortable "aws" args signal
    if out.aborted then throw <| IO.userError "Request was aborted"
    if out.exitCode != 0 then
      let msg := out.stderr.trimAscii.toString
      throw <| IO.userError ((msg.dropPrefix? "aws: [ERROR]: ").map (·.toString) |>.getD msg)
    require (Json.parse out.stdout)

/-- Where a bearer-token request goes: the pinned endpoint, else the regional Bedrock endpoint.
Whatever the region's source (an ARN, `--region`, the environment, or a profile), it must be a
region name, so that the token only goes to a host named `bedrock-runtime.<region>.amazonaws.com`. -/
def bearerEndpoint (target : BedrockTarget) (region : String) : Except String String :=
  match target.endpoint with
  | some endpoint => .ok endpoint
  | none =>
    if isRegionName region then .ok s!"https://bedrock-runtime.{region}.amazonaws.com"
    else .error s!"Invalid AWS region \"{region}\"."

/-- Bearer token: POST to the regional endpoint with curl; the token goes in a private header file. -/
def converseViaBearer (token : String) (target : BedrockTarget) (modelId : String) (body : Json)
    (timeoutSeconds : Nat) (signal : AbortSignal) : IO Json := do
  if token.contains '\n' || token.contains '\r' then throw <| IO.userError "The Bedrock bearer token contains a newline."
  -- A pinned endpoint needs no region; otherwise an unset one comes from the profile.
  let region ← match target.region, target.endpoint with
    | some r, _ => pure r
    | none, some _ => pure ""
    | none, none => pure ((← regionFromProfile).getD "us-east-1")
  let base ← IO.ofExcept <| (bearerEndpoint target region).mapError IO.userError
  let url := s!"{(base.dropEndWhile (· == '/')).toString}/model/{percentEncode modelId}/converse"
  IO.FS.withTempFile fun bodyHandle bodyPath => IO.FS.withTempFile fun headerHandle headerPath => do
    bodyHandle.putStr (withoutModelId body).compress
    bodyHandle.flush
    headerHandle.putStr s!"Content-Type: application/json\nAccept: application/json\nAuthorization: Bearer {token}\n"
    headerHandle.flush
    let out ← runAbortable "curl" (signal := signal) #["--disable", "--silent", "--show-error",
      "--max-time", toString timeoutSeconds, "--connect-timeout", "15", "--request", "POST",
      "--header", "@" ++ headerPath.toString, "--data-binary", "@" ++ bodyPath.toString,
      "--write-out", "\n%{http_code}", "--url", url]
    if out.aborted then throw <| IO.userError "Request was aborted"
    if out.exitCode != 0 then throw <| IO.userError s!"Bedrock request failed (curl {out.exitCode}): {out.stderr.trimAscii}"
    let lines := out.stdout.splitOn "\n"
    let status := (lines.getLast?.getD "").trimAscii.toString
    let payload := "\n".intercalate lines.dropLast
    if status != "200" then
      let detail := match Json.parse payload with
        | .ok j => (j.getObjValAs? String "message").toOption.getD payload
        | .error _ => payload
      throw <| IO.userError s!"Bedrock returned HTTP {status}: {detail.trimAscii}"
    require (Json.parse payload)

/-- Environment lookup for the variables the provider reads. -/
def providerEnv : IO (String → Option String) := do
  let keys := ["AWS_PROFILE", "AWS_REGION", "AWS_DEFAULT_REGION", "AWS_BEARER_TOKEN_BEDROCK",
    "AWS_BEDROCK_SKIP_AUTH", "AWS_BEDROCK_FORCE_CACHE", "LEAN_AGENT_CACHE_RETENTION"]
  let values ← keys.mapM fun k => return (k, ← IO.getEnv k)
  return fun k => (values.lookup k).join

/-- pi's Bedrock stream function. Never throws: failures become `error` or `aborted` messages. -/
def bedrockStream (env : String → Option String) : StreamFn := fun model messages opts signal onEvent => do
  let started ← nowMs
  let target := resolveBedrockTarget model opts env
  let failure (msg : String) : AssistantMessage :=
    { api := model.api, provider := model.provider, model := model.id, stopReason := .error,
      errorMessage := some msg, timestamp := started }
  let final ← try
      let body ← require (converseRequest model messages opts target env)
      let raw ← match target.auth with
        | .bearer token => converseViaBearer token target model.id body opts.timeoutSeconds signal
        | _ => converseViaCli target body opts.timeoutSeconds signal
      let m := assistantFromResponse model raw started
      pure (if m.stopReason == .error && m.errorMessage.isNone then { m with errorMessage := some "An unknown error occurred" } else m)
    catch e => do
      let m := failure (toString e)
      pure (if ← signal.get then { m with stopReason := .aborted } else m)
  let final := { final with durationMs := some ((← nowMs) - started) }
  emitResponseEvents final onEvent
  return final

end LeanAgent
