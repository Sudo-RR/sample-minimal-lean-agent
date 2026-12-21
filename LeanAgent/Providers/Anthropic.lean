-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Providers.Common

/-! Anthropic Messages, ported from pi (`packages/ai/src/api/anthropic-messages.ts`), MIT; see
THIRD-PARTY-LICENSES. Used by Anthropic, and by gateways that speak the same API (OpenRouter's
Anthropic models, Vercel AI Gateway, Fireworks, MiniMax). API keys only; strict tools,
mid-conversation system messages, effort markers, and message threads are not ported. -/
namespace LeanAgent
open Lean

private def hasSub (s part : String) : Bool := (s.splitOn part).length > 1

/-- pi's `mapThinkingLevelToEffort` for adaptive models (not clamped). -/
def anthropicEffort (model : Model) (level : String) : String :=
  match field? model.thinkingLevelMap level with
  | some (.str v) => v
  | _ => match level with
    | "minimal" | "low" => "low"
    | "medium" => "medium"
    | _ => "high"

def thinkingBudgetFor (level : String) : Nat :=
  match level with
  | "minimal" => 1024 | "low" => 2048 | "medium" => 8192 | _ => 16384

/-- pi's `adjustMaxTokensForThinking`: room for the budget plus at least 1024 answer tokens. -/
def adjustMaxTokensForThinking (base : Option Nat) (modelMax : Nat) (level : String) : Nat × Nat :=
  let budget := thinkingBudgetFor level
  let maxTokens := match base with
    | none => modelMax
    | some b => min (b + budget) modelMax
  let budget := if maxTokens ≤ budget then min budget (maxTokens - 1024) else budget
  (maxTokens, budget)

private def cacheControl (retention : String) (longOk : Bool) : Option Json :=
  if retention == "none" then none
  else some (obj <| [("type", toJson "ephemeral")] ++ (if retention == "long" && longOk then [("ttl", toJson "1h")] else []))

private def contentBlocks (content : Array Content) : Json :=
  let images := content.filterMap fun | .image data mime => some (data, mime) | _ => none
  if images.isEmpty then
    toJson ("\n".intercalate (content.filterMap fun | .text t => some t | _ => none).toList)
  else
    let blocks := content.filterMap fun
      | .text t => some (obj [("type", toJson "text"), ("text", toJson t)])
      | .image data mime => some (obj [("type", toJson "image"), ("source", obj [("type", toJson "base64"),
          ("media_type", toJson mime), ("data", toJson data)])])
      | _ => none
    if content.any (· matches .text _) then toJson blocks
    else toJson (#[obj [("type", toJson "text"), ("text", toJson "(see attached image)")]] ++ blocks)

/-- Claude rejects images in error results: each run becomes a placeholder, the images follow. -/
private def splitErrorImages (content : Array Content) : Array Content × Array Content := Id.run do
  let mut kept := #[]
  let mut images := #[]
  let mut inRun := false
  for c in content do
    match c with
    | .image .. =>
      images := images.push c
      unless inRun do kept := kept.push (.text "(image attached after the tool results)")
      inRun := true
    | other => kept := kept.push other; inRun := false
  return (kept, images)

/-- The `messages` array (pi's `convertMessages`). -/
def anthropicMessages (model : Model) (messages : Array Message) : Array Json := Id.run do
  let normalize (id : String) := (sanitizeIdPart id |>.take 64).toString
  let msgs := transformMessages (collapseSystemMessages messages) model normalize
  let msgs := if msgs[0]?.map (·.role) == some "system" then msgs.extract 1 msgs.size else msgs
  let allowEmptySig := model.compatBool "allowEmptySignature" false
  let mut out : Array Json := #[]
  let mut i := 0
  while i < msgs.size do
    match msgs[i]! with
    | .user content _ =>
      let blocks := content.filterMap fun
        | .text t => if t.trimAscii.isEmpty then none else some (obj [("type", toJson "text"), ("text", toJson t)])
        | .image data mime => some (obj [("type", toJson "image"), ("source", obj [("type", toJson "base64"),
            ("media_type", toJson mime), ("data", toJson data)])])
        | _ => none
      unless blocks.isEmpty do out := out.push (obj [("role", toJson "user"), ("content", toJson blocks)])
      i := i + 1
    | .assistant a =>
      let blocks := a.content.filterMap fun
        | .text t => if t.trimAscii.isEmpty then none else some (obj [("type", toJson "text"), ("text", toJson t)])
        | .thinking t sig red =>
          if red then some (obj [("type", toJson "redacted_thinking"), ("data", toJson sig)])
          else if sig.trimAscii.isEmpty then
            if t.trimAscii.isEmpty then none
            else if allowEmptySig then some (obj [("type", toJson "thinking"), ("thinking", toJson t), ("signature", toJson "")])
            else some (obj [("type", toJson "text"), ("text", toJson t)])
          else some (obj [("type", toJson "thinking"), ("thinking", toJson t), ("signature", toJson sig)])
        | .toolCall id name args _ => some (obj [("type", toJson "tool_use"), ("id", toJson id), ("name", toJson name),
            ("input", args)])
        | _ => none
      unless blocks.isEmpty do out := out.push (obj [("role", toJson "assistant"), ("content", toJson blocks)])
      i := i + 1
    | .toolResult _ =>
      let mut results : Array Json := #[]
      let mut trailing : Array Json := #[]
      while h : i < msgs.size do
        let .toolResult r := msgs[i] | break
        let (content, images) := if r.isError then splitErrorImages r.content else (r.content, #[])
        results := results.push (obj [("type", toJson "tool_result"), ("tool_use_id", toJson r.toolCallId),
          ("content", contentBlocks content), ("is_error", toJson r.isError)])
        unless images.isEmpty do
          trailing := trailing.push (obj [("type", toJson "text"), ("text", toJson
            s!"Images from the error result of tool call {r.toolCallId} ({r.toolName}):")])
          trailing := trailing ++ images.filterMap fun
            | .image data mime => some (obj [("type", toJson "image"), ("source", obj [("type", toJson "base64"),
                ("media_type", toJson mime), ("data", toJson data)])])
            | _ => none
        i := i + 1
      out := out.push (obj [("role", toJson "user"), ("content", toJson (results ++ trailing))])
    | .system _ => i := i + 1
  return out

/-- The request body and `anthropic-beta` values (pi's `buildParams` and `getBetaFeatures`). -/
def anthropicRequest (model : Model) (messages : Array Message) (opts : StreamOptions) (retention : String) :
    Json × List String :=
  let collapsed := collapseSystemMessages messages
  let systemText := match collapsed[0]? with | some (.system s) => s.content | _ => ""
  let longOk := model.compatBool "supportsLongCacheRetention" true
  let cache := cacheControl retention longOk
  let level := opts.reasoning.filter (· != "off")
  let adaptive := model.compatBool "forceAdaptiveThinking" false
  let base := clampMaxTokens model messages (opts.maxTokens.getD model.maxTokens)
  let (maxTokens, budget) := match level with
    | some l => if model.reasoning && !adaptive then
        let (m, b) := adjustMaxTokensForThinking (some base) model.maxTokens l
        let m := clampMaxTokens model messages m
        (m, min b (m - 1024))
      else (base, 0)
    | none => (base, 0)
  let thinking : List (String × Json) :=
    if model.reasoning && level.isNone && field? model.thinkingLevelMap "off" != some .null then
      [("thinking", obj [("type", toJson "disabled")])]
    else match level with
      | some l => if !model.reasoning then [] else if adaptive then
          [("thinking", obj [("type", toJson "adaptive"), ("display", toJson "summarized")]),
           ("output_config", obj [("effort", toJson (anthropicEffort model l))])]
        else [("thinking", obj [("type", toJson "enabled"), ("budget_tokens", toJson (if budget == 0 then 1024 else budget)),
               ("display", toJson "summarized")])]
      | none => []
  let tools := currentTools collapsed
  let eager := model.compatBool "supportsEagerToolInputStreaming" true
  let toolJson := tools.mapIdx fun i t => obj <| [("name", toJson t.name), ("description", toJson t.description)] ++
    (if eager then [("eager_input_streaming", toJson true)] else []) ++
    [("input_schema", obj <| [("type", toJson "object"), ("properties", (field? t.parameters "properties").getD (obj [])),
        ("required", (field? t.parameters "required").getD (toJson (#[] : Array String)))] ++
      (["additionalProperties", "$defs", "definitions"].filterMap fun k => (field? t.parameters k).map (k, ·)))] ++
    (if i + 1 == tools.size && model.compatBool "supportsCacheControlOnTools" true then opt "cache_control" cache else [])
  let msgs := anthropicMessages model messages
  -- Cache the conversation prefix at the last block of a trailing user message.
  let msgs := match cache, msgs.back? with
    | some cc, some last =>
      if str last "role" != "user" then msgs else
      let content := match field? last "content" with
        | some (.arr xs) => toJson (xs.modify (xs.size - 1) (·.setObjVal! "cache_control" cc))
        | some (.str s) => toJson #[obj [("type", toJson "text"), ("text", toJson s), ("cache_control", cc)]]
        | other => other.getD .null
      msgs.pop.push (last.setObjVal! "content" content)
    | _, _ => msgs
  let thinkingOn := model.reasoning && level.isSome
  let temperature := if thinkingOn || !model.compatBool "supportsTemperature" true then [] else opt "temperature" opts.temperature
  let betas := (if !tools.isEmpty && !eager then ["fine-grained-tool-streaming-2025-05-14"] else []) ++
    (if thinkingOn && !adaptive then ["interleaved-thinking-2025-05-14"] else [])
  let body := obj <| [("model", toJson model.id), ("messages", toJson msgs), ("max_tokens", toJson maxTokens),
      ("stream", toJson true)] ++
    (if systemText.isEmpty then [] else [("system", toJson #[obj ([("type", toJson "text"), ("text", toJson systemText)] ++
      opt "cache_control" cache)])]) ++ temperature ++ (if toolJson.isEmpty then [] else [("tools", toJson toolJson)]) ++
    thinking ++ ((opts.toolChoice.map fun c => [("tool_choice", obj [("type", toJson c)])]).getD [])
  (body, betas)

def anthropicStopReason (reason : String) (details : Json) : Except String (StopReason × Option String) :=
  match reason with
  | "end_turn" | "pause_turn" | "stop_sequence" => .ok (.stop, none)
  | "max_tokens" => .ok (.length, none)
  | "tool_use" => .ok (.toolUse, none)
  | "refusal" => .ok (.error, some ((details.getObjValAs? String "explanation").toOption.getD "The model refused to complete the request"))
  | "sensitive" => .ok (.error, some "Provider stopped with: sensitive")
  | r => .error s!"Unhandled stop reason: {r}"

/-- Anthropic's HTTP error text: `<status> <message>` or `<status> <compact JSON body>`. -/
def anthropicHttpError (status : Nat) (body : String) : String :=
  if body.trimAscii.isEmpty then s!"{status} status code (no body)"
  else match Json.parse body with
    | .ok j => match (j.getObjValAs? String "message").toOption with
      | some m => s!"{status} {m}"
      | none => s!"{status} {j.compress}"
    | .error _ => s!"{status} {body.trimAscii}"

private def usageFrom (prior : Usage) (u : Json) (replaceOnly : Bool) : Usage :=
  let get (j : Json) (k : String) (d : Nat) : Nat :=
    match field? j k with
    | some (.num n) => n.toFloat.toUInt64.toNat
    | _ => if replaceOnly then d else 0
  let cc := (field? u "cache_creation").getD (obj [])
  let input := get u "input_tokens" prior.input
  let output := get u "output_tokens" prior.output
  let cacheRead := get u "cache_read_input_tokens" prior.cacheRead
  let cacheWrite := get u "cache_creation_input_tokens" prior.cacheWrite
  let reasoning := ((field? u "output_tokens_details").bind (·.getObjValAs? Nat "thinking_tokens" |>.toOption)) <|> prior.reasoning
  { input, output, cacheRead, cacheWrite, cacheWrite1h := get cc "ephemeral_1h_input_tokens" prior.cacheWrite1h, reasoning,
    totalTokens := input + output + cacheRead + cacheWrite }

/-- pi's Anthropic Messages stream function. -/
def anthropicStream : StreamFn := fun model messages opts signal onEvent => do
  let p ← Partial.new model onEvent
  runProvider model p signal do
    let envToken ← IO.getEnv "ANTHROPIC_AUTH_TOKEN"
    let authToken := if model.provider == "anthropic" then envToken.filter (!·.isEmpty) else none
    let keyHeaders ← match opts.apiKey, authToken with
      | some k, _ => if k.isEmpty then pure #[] else pure #[("X-Api-Key", k)]
      | none, some t => pure #[("Authorization", s!"Bearer {t}")]
      | none, none => pure #[]
    if keyHeaders.isEmpty && !opts.headers.any (fun (k, _) => ["authorization", "x-api-key", "cf-aig-authorization"].contains k.toLower) then
      throw <| IO.userError s!"No API key for provider: {model.provider}"
    let retention ← cacheRetention opts
    let (body, betas) := anthropicRequest model messages opts retention
    let openrouter := model.provider == "openrouter" || hasSub model.baseUrl "openrouter.ai"
    let affinity := match opts.sessionId with
      | some sid => if model.compatBool "sendSessionAffinityHeaders" openrouter && retention != "none" then
          #[(if openrouter then "x-session-id" else "x-session-affinity", sid)] else #[]
      | none => #[]
    let ua ← userAgent
    let headers := mergeHeaders [#[("Accept", "application/json"), ("anthropic-version", "2023-06-01")], keyHeaders,
      #[("User-Agent", ua), ("accept", "application/json"), ("anthropic-dangerous-direct-browser-access", "true")],
      affinity, model.headers, opts.headers, #[("content-type", "application/json")],
      if betas.isEmpty then #[] else #[("anthropic-beta", ",".intercalate betas)]]
    let blocks ← IO.mkRef (#[] : Array (Nat × Nat))
    let started ← IO.mkRef false
    let stopped ← IO.mkRef false
    let handled := ["message_start", "message_delta", "message_stop", "content_block_start", "content_block_delta", "content_block_stop"]
    let handle (event : String) (ev : Json) : IO Unit := do
      unless handled.contains event do return
      let index := (ev.getObjValAs? Nat "index").toOption.getD 0
      let contentIndex := do return ((← blocks.get).find? (·.1 == index)).map (·.2)
      match str ev "type" with
      | "message_start" =>
        started.set true
        let msg := (field? ev "message").getD (obj [])
        if let some u := field? msg "usage" then p.ref.modify fun m => { m with usage := usageFrom {} u false }
      | "content_block_start" =>
        let block := (field? ev "content_block").getD (obj [])
        let opened ← match str block "type" with
          | "text" => do pure (some (← p.open (Content.text (str block "text"))))
          | "thinking" => do pure (some (← p.open (Content.thinking (str block "thinking") (str block "signature"))))
          | "redacted_thinking" => do pure (some (← p.open (Content.thinking "[Reasoning redacted]" (str block "data") true)))
          | "tool_use" => do pure (some (← p.open (Content.toolCall (str block "id") (str block "name") ((field? block "input").getD (obj [])))))
          | "fallback" => do
            unless (← p.ref.get).content.isEmpty do
              throw <| IO.userError "Anthropic performed an unsupported mid-output model fallback"
            pure none
          | _ => pure none
        if let some i := opened then blocks.modify (·.push (index, i))
      | "content_block_delta" =>
        let delta := (field? ev "delta").getD (obj [])
        let some i ← contentIndex | return
        let current : Option Content := (← p.ref.get).content[i]?
        match str delta "type", current with
        | "text_delta", some (.text ..) => p.appendText i (str delta "text")
        | "thinking_delta", some (.thinking ..) => p.appendThinking i (str delta "thinking")
        | "input_json_delta", some (.toolCall ..) => p.appendArgs i (str delta "partial_json")
        | "signature_delta", some (.thinking ..) =>
          p.modifyBlock i fun | .thinking t s r => .thinking t (s ++ str delta "signature") r | b => b
        | _, _ => pure ()
      | "content_block_stop" =>
        let some i ← contentIndex | return
        blocks.modify (·.filter (·.1 != index))
        let current : Option Content := (← p.ref.get).content[i]?
        match current with
        | some (.text ..) => p.emit "text_end" (some i)
        | some (.thinking ..) => p.emit "thinking_end" (some i)
        | some (.toolCall id name _ _) =>
          let (args, err) := parseToolArguments (← p.rawArgs i)
          p.modifyBlock i fun _ => .toolCall id name args err
          p.emit "toolcall_end" (some i)
        | _ => pure ()
      | "message_delta" =>
        let delta := (field? ev "delta").getD (obj [])
        if let some r := (delta.getObjValAs? String "stop_reason").toOption then
          let (stopReason, err) ← IO.ofExcept ((anthropicStopReason r ((field? delta "stop_details").getD (obj []))).mapError IO.userError)
          p.ref.modify fun m => { m with stopReason, rawStopReason := some r, errorMessage := err }
        if let some u := field? ev "usage" then p.ref.modify fun m => { m with usage := usageFrom m.usage u true }
      | "message_stop" => stopped.set true
      | _ => pure ()
    streamSse (joinUrl model.baseUrl "/v1/messages?beta=true") headers body opts.timeoutSeconds signal handle
      (onStart := p.emit "start") (formatError := some anthropicHttpError) (rawErrorEvents := true) (checkErrorField := false)
    if (← started.get) && !(← stopped.get) then throw <| IO.userError "Anthropic stream ended before message_stop"
    if (← p.ref.get).stopReason == .pending then throw <| IO.userError "Anthropic stream ended without a stop reason"

end LeanAgent
