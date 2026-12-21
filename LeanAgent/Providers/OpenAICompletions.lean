-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Providers.Common

/-! OpenAI Chat Completions, ported from pi (`packages/ai/src/api/openai-completions.ts`), MIT; see
THIRD-PARTY-LICENSES. This one API reaches most OpenAI-compatible providers (OpenRouter, Groq,
DeepSeek, Together, Cerebras, local servers, ...), so compatibility flags are detected per provider
as pi does and overridden by the catalog's `compat`. Strict JSON-schema tools and grammar tools are
not ported. -/
namespace LeanAgent
open Lean

private def hasSub (s part : String) : Bool := (s.splitOn part).length > 1

structure CompletionsCompat where
  supportsStore : Bool
  supportsDeveloperRole : Bool
  supportsReasoningEffort : Bool
  supportsUsageInStreaming : Bool
  supportsFinishReason : Bool
  maxTokensField : String
  requiresToolResultName : Bool
  requiresAssistantAfterToolResult : Bool
  requiresNonNullAssistantContent : Bool
  requiresThinkingAsText : Bool
  requiresReasoningContentOnAssistantMessages : Bool
  thinkingFormat : String
  anthropicCacheControl : Bool
  sendSessionAffinityHeaders : Bool
  sessionAffinityFormat : String
  supportsLongCacheRetention : Bool
  promptCacheKeyMode : String

/-- pi's `getCompat`: detected defaults, overridden field by field by `model.compat`. -/
def completionsCompat (m : Model) : CompletionsCompat :=
  let url := m.baseUrl.toLower
  let p := m.provider
  let is (ps : List String) (urls : List String) := ps.contains p || urls.any (hasSub url ·)
  let zai := is ["zai", "zai-coding-cn"] ["api.z.ai", "open.bigmodel.cn"]
  let together := is ["together"] ["api.together.ai", "api.together.xyz"]
  let moonshot := is ["moonshotai", "moonshotai-cn"] ["api.moonshot."]
  let openrouter := is ["openrouter"] ["openrouter.ai"]
  let nvidia := is ["nvidia"] ["integrate.api.nvidia.com"]
  let antLing := is ["ant-ling"] ["api.ant-ling.com"]
  let cerebras := is ["cerebras"] ["cerebras.ai"]
  let deepseek := is ["deepseek"] ["deepseek.com"]
  let grok := is ["xai"] ["api.x.ai"]
  let opencode := is ["opencode"] ["opencode.ai"]
  let nonStandard := nvidia || cerebras || grok || together || hasSub url "chutes.ai" || deepseek || zai || moonshot ||
    opencode || antLing
  let useMaxTokens := hasSub url "chutes.ai" || deepseek || moonshot || together || nvidia || antLing || zai
  let b (k : String) (d : Bool) := m.compatBool k d
  { supportsStore := b "supportsStore" !nonStandard
    supportsDeveloperRole := b "supportsDeveloperRole"
      ((openrouter && (m.id.startsWith "anthropic/" || m.id.startsWith "openai/")) || (!nonStandard && !openrouter))
    supportsReasoningEffort := b "supportsReasoningEffort" !(grok || zai || moonshot || together || nvidia || antLing)
    supportsUsageInStreaming := b "supportsUsageInStreaming" true
    supportsFinishReason := b "supportsFinishReason" true
    maxTokensField := (m.compatString "maxTokensField").getD (if useMaxTokens then "max_tokens" else "max_completion_tokens")
    requiresToolResultName := b "requiresToolResultName" false
    requiresAssistantAfterToolResult := b "requiresAssistantAfterToolResult" false
    requiresNonNullAssistantContent := b "requiresNonNullAssistantContent" false
    requiresThinkingAsText := b "requiresThinkingAsText" false
    requiresReasoningContentOnAssistantMessages := b "requiresReasoningContentOnAssistantMessages" deepseek
    thinkingFormat := (m.compatString "thinkingFormat").getD
      (if deepseek then "deepseek" else if zai then "zai" else if together then "together" else if antLing then "ant-ling"
       else if openrouter then "openrouter" else "openai")
    anthropicCacheControl := (m.compatString "cacheControlFormat").map (· == "anthropic") |>.getD
      (p == "openrouter" && m.id.startsWith "anthropic/")
    sendSessionAffinityHeaders := b "sendSessionAffinityHeaders" openrouter
    sessionAffinityFormat := (m.compatString "sessionAffinityFormat").getD (if openrouter then "openrouter" else "openai")
    supportsLongCacheRetention := b "supportsLongCacheRetention" !(together || nvidia || antLing || hasSub url "cloudflare")
    promptCacheKeyMode := (m.compatString "promptCacheKeyMode").getD "auto" }

/-- pi's tool-call id normalizer for Chat Completions. -/
def completionsToolCallId (model : Model) (id : String) : String :=
  match id.splitOn "|" with
  | callId :: rest@(_ :: _) =>
    let callId := sanitizeIdPart callId
    let itemId := sanitizeIdPart ("|".intercalate rest)
    let combined := if itemId.isEmpty then callId else s!"{callId}_{itemId}"
    if combined.length ≤ 40 then combined else s!"{(callId.take (max 1 (40 - 8 - 1))).toString}_{((shortHash id).take 8).toString}"
  | _ => if model.provider == "openai" then (id.take 40).toString else id

/-- OpenRouter-style `reasoning_details` stored in a thinking signature, if it holds a valid array. -/
private def reasoningDetails (sig : String) : Option (Array Json) :=
  match Json.parse sig with
  | .ok (.arr xs) =>
    if !xs.isEmpty && xs.all (fun d => ["reasoning.summary", "reasoning.encrypted", "reasoning.text"].contains (str d "type"))
    then some xs else none
  | _ => none

/-- The Chat Completions `messages` array (pi's `convertMessages`). -/
def completionsMessages (model : Model) (c : CompletionsCompat) (messages : Array Message) : Array Json := Id.run do
  let msgs := transformMessages (collapseSystemMessages messages) model (completionsToolCallId model)
  let role := if model.reasoning && c.supportsDeveloperRole then "developer" else "system"
  let mut out : Array Json := #[]
  let mut lastRole := ""
  let mut i := 0
  let bridge := obj [("role", toJson "assistant"), ("content", toJson "I have processed the tool results.")]
  while i < msgs.size do
    let m := msgs[i]!
    if c.requiresAssistantAfterToolResult && lastRole == "toolResult" && m.role == "user" then out := out.push bridge
    match m with
    | .system s =>
      unless s.content.isEmpty do out := out.push (obj [("role", toJson role), ("content", toJson s.content)])
      i := i + 1
    | .user content _ =>
      let parts := content.filterMap fun
        | .text t => if t.isEmpty then none else some (obj [("type", toJson "text"), ("text", toJson t)])
        | .image data mime => some (obj [("type", toJson "image_url"),
            ("image_url", obj [("url", toJson s!"data:{mime};base64,{data}")])])
        | _ => none
      unless parts.isEmpty do
        out := out.push (obj [("role", toJson "user"), ("content", toJson parts)])
        lastRole := "user"
      i := i + 1
    | .assistant a =>
      let text := String.join (a.content.filterMap fun | .text t => if t.trimAscii.isEmpty then none else some t | _ => none).toList
      let thinkings := a.content.filterMap fun | .thinking t sig _ => if t.trimAscii.isEmpty then none else some (t, sig) | _ => none
      let details := a.content.findSome? fun | .thinking _ sig _ => reasoningDetails sig | _ => none
      let mut fields : List (String × Json) := [("role", toJson "assistant")]
      let mut content : Json := if c.requiresAssistantAfterToolResult || c.requiresNonNullAssistantContent then toJson "" else .null
      if !thinkings.isEmpty && c.requiresThinkingAsText then
        content := toJson (#[obj [("type", toJson "text"), ("text", toJson ("\n\n".intercalate (thinkings.map (·.1)).toList))]] ++
          (if text.isEmpty then #[] else #[obj [("type", toJson "text"), ("text", toJson text)]]))
      else
        if !text.isEmpty then content := toJson text
        if details.isNone then
          if let some (_, sig) := thinkings[0]? then
            let sig := if model.provider == "opencode-go" && sig == "reasoning" then "reasoning_content" else sig
            if ["reasoning", "reasoning_content", "reasoning_text"].contains sig then
              fields := fields ++ [(sig, toJson ("\n".intercalate (thinkings.map (·.1)).toList))]
      let calls := a.content.filterMap fun
        | .toolCall id name args _ => some (obj [("id", toJson id), ("type", toJson "function"),
            ("function", obj [("name", toJson name), ("arguments", toJson args.compress)])])
        | _ => none
      fields := [("role", toJson "assistant"), ("content", content)] ++ fields.drop 1
      unless calls.isEmpty do fields := fields ++ [("tool_calls", toJson calls)]
      if let some d := details then fields := fields ++ [("reasoning_details", toJson d)]
      if c.requiresReasoningContentOnAssistantMessages && model.reasoning && !fields.any (·.1 == "reasoning_content") then
        fields := fields ++ [("reasoning_content", toJson "")]
      let emptyContent := content == .null || content == toJson ""
      unless emptyContent && calls.isEmpty do
        out := out.push (obj fields)
        lastRole := "assistant"
      i := i + 1
    | .toolResult _ =>
      let mut images : Array Json := #[]
      while h : i < msgs.size do
        let .toolResult r := msgs[i] | break
        let text := "\n".intercalate (r.content.filterMap fun | .text t => some t | _ => none).toList
        let imgs := r.content.filterMap fun
          | .image data mime => some (obj [("type", toJson "image_url"), ("image_url", obj [("url", toJson s!"data:{mime};base64,{data}")])])
          | _ => none
        let body := if !text.trimAscii.isEmpty then text else if !imgs.isEmpty then "(see attached image)" else "(no tool output)"
        out := out.push (obj <| [("role", toJson "tool"), ("content", toJson body), ("tool_call_id", toJson r.toolCallId)] ++
          (if c.requiresToolResultName then [("name", toJson r.toolName)] else []))
        if model.input.contains "image" then images := images ++ imgs
        i := i + 1
      if images.isEmpty then lastRole := "toolResult"
      else
        if c.requiresAssistantAfterToolResult then out := out.push bridge
        out := out.push (obj [("role", toJson "user"), ("content", toJson (#[obj [("type", toJson "text"),
          ("text", toJson "Attached image(s) from tool result:")]] ++ images))])
        lastRole := "user"
  return out

/-- Mark the first instruction message and the last text-bearing message for Anthropic-style caching. -/
private def addCacheControl (msgs : Array Json) (marker : Json) : Array Json := Id.run do
  let mut out := msgs
  if let some i := out.findIdx? (fun m => ["system", "developer"].contains (str m "role")) then
    let m := out[i]!
    out := out.set! i (m.setObjVal! "content" (toJson #[obj [("type", toJson "text"), ("text", (field? m "content").getD (toJson "")),
      ("cache_control", marker)]]))
  let last := (out.zipIdx.toList.reverse.find? fun (m, _) =>
    ["user", "assistant", "tool"].contains (str m "role") && match field? m "content" with
      | some (.str s) => !s.isEmpty | some (.arr xs) => xs.any (str · "type" == "text") | _ => false).map (·.2)
  if let some i := last then
    let m := out[i]!
    let content := match field? m "content" with
      | some (.str s) => toJson #[obj [("type", toJson "text"), ("text", toJson s), ("cache_control", marker)]]
      | some (.arr xs) =>
        let lastText := (xs.zipIdx.toList.reverse.find? (str ·.1 "type" == "text")).map (·.2)
        toJson (xs.mapIdx fun j part => if some j == lastText then part.setObjVal! "cache_control" marker else part)
      | other => other.getD .null
    out := out.set! i (m.setObjVal! "content" content)
  return out

private def thinkingFields (m : Model) (c : CompletionsCompat) (effort : Option String) : List (String × Json) :=
  if !m.reasoning then [] else
  let mapped (lvl : String) : Option Json := field? m.thinkingLevelMap lvl
  let value (e : String) : String := match mapped e with | some (.str v) => v | _ => e
  let offValue := mapped "off"
  match c.thinkingFormat, effort with
  | "zai", some e => [("thinking", obj [("type", toJson "enabled"), ("clear_thinking", toJson false)])] ++
      (if c.supportsReasoningEffort then [("reasoning_effort", toJson (value e))] else [])
  | "zai", none => [("thinking", obj [("type", toJson "disabled")])]
  | "qwen", some e => [("enable_thinking", toJson true)] ++
      (if c.supportsReasoningEffort then [("reasoning_effort", toJson (value e))] else [])
  | "qwen", none => [("enable_thinking", toJson false)]
  | "qwen-chat-template", e => [("chat_template_kwargs", obj [("enable_thinking", toJson e.isSome), ("preserve_thinking", toJson true)])]
  | "deepseek", some e => [("thinking", obj [("type", toJson "enabled")])] ++
      (if c.supportsReasoningEffort then [("reasoning_effort", toJson (value e))] else [])
  | "deepseek", none => if offValue == some .null then [] else [("thinking", obj [("type", toJson "disabled")])]
  | "openrouter", some e => [("reasoning", obj [("effort", toJson (value e))])]
  | "openrouter", none => match offValue with
    | some .null => []
    | some (.str v) => [("reasoning", obj [("effort", toJson v)])]
    | _ => [("reasoning", obj [("effort", toJson "none")])]
  | "ant-ling", some e => match mapped e with | some (.str v) => [("reasoning", obj [("effort", toJson v)])] | _ => []
  | "together", some e => [("reasoning", obj [("enabled", toJson true)])] ++
      (if c.supportsReasoningEffort then [("reasoning_effort", toJson (value e))] else [])
  | "together", none => [("reasoning", obj [("enabled", toJson false)])]
  | "string-thinking", some e => [("thinking", toJson (value e))]
  | "string-thinking", none => match offValue with
    | some .null => []
    | some (.str v) => [("thinking", toJson v)]
    | _ => [("thinking", toJson "none")]
  | _, some e => if c.supportsReasoningEffort then [("reasoning_effort", toJson (value e))] else []
  | _, none => match offValue with
    | some (.str v) => if c.supportsReasoningEffort then [("reasoning_effort", toJson v)] else []
    | _ => []

/-- The request body (pi's `buildParams`). -/
def completionsBody (model : Model) (messages : Array Message) (opts : StreamOptions) (retention : String) : Json :=
  let c := completionsCompat model
  let effort := opts.reasoning.map model.clampThinkingLevel |>.filter (· != "off")
  let msgs := completionsMessages model c messages
  let marker := obj <| [("type", toJson "ephemeral")] ++
    (if retention == "long" && c.supportsLongCacheRetention then [("ttl", toJson "1h")] else [])
  let msgs := if c.anthropicCacheControl && retention != "none" then addCacheControl msgs marker else msgs
  let tools := currentTools (collapseSystemMessages messages)
  let toolJson := tools.map fun t => obj [("type", toJson "function"),
    ("function", obj [("name", toJson t.name), ("description", toJson t.description), ("parameters", t.parameters)])]
  let toolJson := if c.anthropicCacheControl && retention != "none" && !toolJson.isEmpty then
      toolJson.modify (toolJson.size - 1) (·.setObjVal! "cache_control" marker) else toolJson
  let maxTokens := clampMaxTokens model messages (opts.maxTokens.getD model.maxTokens)
  let cacheKey := match opts.sessionId with
    | some sid =>
      let enabled := c.promptCacheKeyMode == "enabled" || (c.promptCacheKeyMode == "auto" &&
        (hasSub model.baseUrl "api.openai.com" || (retention == "long" && c.supportsLongCacheRetention)))
      if retention != "none" && enabled then [("prompt_cache_key", toJson (String.ofList (sid.toList.take 64)))] else []
    | none => []
  obj <| [("model", toJson model.id), ("messages", toJson msgs), ("stream", toJson true)] ++ cacheKey ++
    (if retention == "long" && c.supportsLongCacheRetention && !cacheKey.isEmpty then [("prompt_cache_retention", toJson "24h")] else []) ++
    (if c.supportsUsageInStreaming then [("stream_options", obj [("include_usage", toJson true)])] else []) ++
    (if c.supportsStore then [("store", toJson false)] else []) ++
    [(c.maxTokensField, toJson maxTokens)] ++ opt "temperature" opts.temperature ++
    (if toolJson.isEmpty then [] else [("tools", toJson toolJson)]) ++ opt "tool_choice" opts.toolChoice ++
    thinkingFields model c effort ++
    ((model.compatFlag? "openRouterRouting").map (fun r => [("provider", r)])).getD []

def completionsStopReason : Option String → StopReason × Option String
  | none | some "stop" | some "end" => (.stop, none)
  | some "length" => (.length, none)
  | some "function_call" | some "tool_calls" => (.toolUse, none)
  | some r => (.error, some s!"Provider finish_reason: {r}")

def completionsUsage (u : Json) : Usage :=
  let n (j : Json) (k : String) := (j.getObjValAs? Nat k).toOption.getD 0
  let details := (field? u "prompt_tokens_details").getD (obj [])
  let prompt := n u "prompt_tokens"
  let cacheRead := ((details.getObjValAs? Nat "cached_tokens").toOption <|> (u.getObjValAs? Nat "prompt_cache_hit_tokens").toOption <|>
    (u.getObjValAs? Nat "cached_tokens").toOption).getD 0
  let cacheWrite := n details "cache_write_tokens"
  let input := prompt - cacheRead - cacheWrite
  let output := n u "completion_tokens"
  let reasoning := n ((field? u "completion_tokens_details").getD (obj [])) "reasoning_tokens"
  { input, output, cacheRead, cacheWrite, reasoning := some reasoning, totalTokens := input + output + cacheRead + cacheWrite }

/-- pi's Chat Completions stream function. -/
def openaiCompletionsStream : StreamFn := fun model messages opts signal onEvent => do
  let p ← Partial.new model onEvent
  runProvider model p signal do
    let key ← IO.ofExcept ((requireApiKey model opts).mapError IO.userError)
    let retention ← cacheRetention opts
    let c := completionsCompat model
    let affinity := match opts.sessionId with
      | some sid => if c.sendSessionAffinityHeaders && retention != "none" then
          (if c.sessionAffinityFormat == "openrouter" then #[("x-session-id", sid)]
           else if c.sessionAffinityFormat == "openai-nosession" then #[("x-client-request-id", sid), ("x-session-affinity", sid)]
           else #[("session_id", sid), ("x-client-request-id", sid), ("x-session-affinity", sid)]) else #[]
      | none => #[]
    let headers := mergeHeaders [#[("User-Agent", ← userAgent), ("Accept", "application/json"),
      ("Authorization", s!"Bearer {key}")], model.headers, affinity, opts.headers, #[("Content-Type", "application/json")]]
    let text ← IO.mkRef (none : Option Nat)
    let thinking ← IO.mkRef (none : Option Nat)
    let tools ← IO.mkRef (#[] : Array (Option Nat × Option String × Nat))
    let finish ← IO.mkRef (none : Option String)
    let handle (_ : String) (chunk : Json) : IO Unit := do
      if let some u := field? chunk "usage" then
        if u != .null then p.ref.modify fun m => { m with usage := completionsUsage u }
      let some choice := ((chunk.getObjValAs? (Array Json) "choices").toOption.getD #[])[0]? | return
      if (field? chunk "usage").isNone then
        if let some u := field? choice "usage" then p.ref.modify fun m => { m with usage := completionsUsage u }
      if let some r := (choice.getObjValAs? String "finish_reason").toOption then finish.set (some r)
      let delta := (field? choice "delta").getD (obj [])
      let reasoningField := ["reasoning_content", "reasoning", "reasoning_text"].find? fun k =>
        !((delta.getObjValAs? String k).toOption.getD "").isEmpty
      if let some k := reasoningField then
        let i ← match ← thinking.get with
          | some i => pure i
          | none => do
            let sig := if model.provider == "opencode-go" && k == "reasoning" then "reasoning_content" else k
            let i ← p.open (.thinking "" sig)
            thinking.set (some i); pure i
        p.appendThinking i (str delta k)
      if let some (.arr details) := field? delta "reasoning_details" then
        unless details.isEmpty do
          let i ← match ← thinking.get with
            | some i => pure i
            | none => do let i ← p.open (.thinking "" ""); thinking.set (some i); pure i
          -- Keep the details, so the next request can replay them.
          p.modifyBlock i fun
            | .thinking t sig r =>
              let prior := (reasoningDetails sig).getD #[]
              .thinking t (toJson (prior ++ details)).compress r
            | b => b
      let content := str delta "content"
      unless content.isEmpty do
        let i ← match ← text.get with
          | some i => pure i
          | none => do let i ← p.open (.text ""); text.set (some i); pure i
        p.appendText i content
      for tc in ((delta.getObjValAs? (Array Json) "tool_calls").toOption.getD #[]) do
        let index := (tc.getObjValAs? Nat "index").toOption
        let id := (tc.getObjValAs? String "id").toOption.filter (!·.isEmpty)
        let fn := (field? tc "function").getD (obj [])
        let known ← tools.get
        let existing := known.find? fun (ix, cid, _) => (index.isSome && ix == index) || (id.isSome && cid == id)
        let i ← match existing with
          | some (_, _, i) => pure i
          | none => do
            let i ← p.open (.toolCall (id.getD "") (str fn "name") (obj []))
            tools.modify (·.push (index, id, i)); pure i
        p.modifyBlock i fun
          | .toolCall cid name args err => .toolCall (if cid.isEmpty then id.getD "" else cid)
              (if name.isEmpty then str fn "name" else name) args err
          | b => b
        p.appendArgs i (str fn "arguments")
    streamSse (joinUrl model.baseUrl "/chat/completions") headers (completionsBody model messages opts retention)
      opts.timeoutSeconds signal handle (onStart := p.emit "start")
    p.finishBlocks
    let reason ← finish.get
    let hasCalls := !(← p.ref.get).toolCalls.isEmpty
    let (stopReason, err) := if reason.isNone && !c.supportsFinishReason then
        ((if hasCalls then StopReason.toolUse else .stop), none)
      else completionsStopReason reason
    if reason.isNone && c.supportsFinishReason then throw <| IO.userError "Stream ended without finish_reason"
    let errorMessage := if stopReason == .error then some (err.getD "Provider returned an error stop reason") else none
    p.ref.modify fun m => { m with stopReason, rawStopReason := reason, errorMessage }

end LeanAgent
