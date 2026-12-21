-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Providers.Common

/-! OpenAI Responses, ported from pi (`packages/ai/src/api/openai-responses.ts` and
`openai-responses-shared.ts`), MIT; see THIRD-PARTY-LICENSES. Used by OpenAI, xAI, Meta, and
OpenCode models. Grammar tools, strict schemas, tool-search items, and mid-conversation effort
updates are not ported. -/
namespace LeanAgent
open Lean

private def hasSub (s part : String) : Bool := (s.splitOn part).length > 1

private def openaiToolProviders : List String := ["openai", "openai-codex", "opencode"]

private def normalizeIdPart (s : String) : String :=
  ((sanitizeIdPart s).take 64).toString.dropEndWhile (· == '_') |>.toString

/-- pi's tool-call id normalizer for Responses (ids are `call_id|item_id`). -/
def responsesToolCallId (model : Model) (id : String) : String :=
  if !openaiToolProviders.contains model.provider then normalizeIdPart id
  else match id.splitOn "|" with
    | callId :: rest@(_ :: _) =>
      let c := normalizeIdPart callId
      let i := normalizeIdPart ("|".intercalate rest)
      let i := if i.startsWith "fc_" then i else normalizeIdPart ("fc_" ++ i)
      s!"{c}|{i}"
    | _ => normalizeIdPart id

private def dataUrl (data mime : String) : String := s!"data:{mime};base64,{data}"

/-- The `input` items (pi's `convertResponsesMessages`). -/
def responsesInput (model : Model) (messages : Array Message) : Array Json := Id.run do
  let msgs := transformMessages (collapseSystemMessages messages) model (responsesToolCallId model)
  let role := if model.reasoning && model.compatBool "supportsDeveloperRole" true then "developer" else "system"
  let mut out : Array Json := #[]
  let mut msgIndex := 0
  for m in msgs do
    match m with
    | .system s =>
      unless s.content.isEmpty do out := out.push (obj [("role", toJson role), ("content", toJson s.content)])
    | .user content _ =>
      let parts := content.filterMap fun
        | .text t => some (obj [("type", toJson "input_text"), ("text", toJson t)])
        | .image data mime => some (obj [("type", toJson "input_image"), ("detail", toJson "auto"), ("image_url", toJson (dataUrl data mime))])
        | _ => none
      if parts.isEmpty then continue
      out := out.push (obj [("role", toJson "user"), ("content", toJson parts)])
      msgIndex := msgIndex + 1
    | .assistant a =>
      let sameModel := a.provider == model.provider && a.api == model.api && a.model == model.id
      let differentModel := a.provider == model.provider && a.api == model.api && a.model != model.id
      let mut items : Array Json := #[]
      let mut k := 0
      for c in a.content do
        match c with
        | .thinking _ sig _ =>
          if let .ok item := Json.parse sig then
            if !sig.isEmpty then items := items.push item
        | .text t =>
          let id := if k == 0 then s!"msg_pi_{msgIndex}" else s!"msg_pi_{msgIndex}_{k}"
          k := k + 1
          items := items.push (obj [("type", toJson "message"), ("role", toJson "assistant"),
            ("content", toJson #[obj [("type", toJson "output_text"), ("text", toJson t), ("annotations", toJson (#[] : Array Json))]]),
            ("status", toJson "completed"), ("id", toJson id)])
        | .toolCall id name args _ =>
          let (callId, itemId) := match id.splitOn "|" with
            | callId :: rest@(_ :: _) => (callId, some ("|".intercalate rest))
            | _ => (id, none)
          let itemId := itemId.filter fun i => !differentModel && i.startsWith "fc_"
          items := items.push (obj <| [("type", toJson "function_call")] ++ opt "id" itemId ++
            [("call_id", toJson callId), ("name", toJson name), ("arguments", toJson args.compress)])
        | _ => pure ()
      let _ := sameModel
      if items.isEmpty then continue
      out := out ++ items
      msgIndex := msgIndex + 1
    | .toolResult r =>
      let callId := (r.toolCallId.splitOn "|").head!
      let text := "\n".intercalate (r.content.filterMap fun | .text t => some t | _ => none).toList
      let images := r.content.filterMap fun | .image data mime => some (data, mime) | _ => none
      let output : Json := if images.isEmpty || !model.input.contains "image" then
          toJson (if !text.trimAscii.isEmpty then text else if !images.isEmpty then "(see attached image)" else "(no tool output)")
        else toJson ((if text.trimAscii.isEmpty then #[] else #[obj [("type", toJson "input_text"), ("text", toJson text)]]) ++
          images.map fun (data, mime) => obj [("type", toJson "input_image"), ("detail", toJson "auto"), ("image_url", toJson (dataUrl data mime))])
      out := out.push (obj [("type", toJson "function_call_output"), ("call_id", toJson callId), ("output", output)])
      msgIndex := msgIndex + 1
  return out

/-- The request body (pi's `buildParams`). -/
def responsesBody (model : Model) (messages : Array Message) (opts : StreamOptions) (retention : String) : Json :=
  let effort := opts.reasoning.map model.clampThinkingLevel |>.filter (· != "off")
  let longOk := model.compatBool "supportsLongCacheRetention" true
  let tools := currentTools (collapseSystemMessages messages)
  let strict := model.compatBool "supportsStrictMode" false
  let toolJson := tools.map fun t => obj <| [("type", toJson "function"), ("name", toJson t.name),
    ("description", toJson t.description), ("parameters", t.parameters)] ++ (if strict then [("strict", toJson false)] else [])
  let reasoning : List (String × Json) := if !model.reasoning then [] else
    match effort with
    | some e => [("reasoning", obj [("effort", toJson ((model.thinkingValue e).getD e)), ("summary", toJson "auto")]),
                 ("include", toJson #["reasoning.encrypted_content"])]
    | none => (match field? model.thinkingLevelMap "off" with
        | some .null => []
        | some (.str v) => [("reasoning", obj [("effort", toJson v)])]
        | _ => [("reasoning", obj [("effort", toJson "none")])]) ++
      (if model.provider == "xai" then [("include", toJson #["reasoning.encrypted_content"])] else [])
  let maxTokens := clampMaxTokens model messages (opts.maxTokens.getD model.maxTokens)
  let cacheKey := match opts.sessionId with
    | some sid => if retention != "none" && model.compatString "promptCacheKeyMode" != some "disabled"
        then [("prompt_cache_key", toJson (String.ofList (sid.toList.take 64)))] else []
    | none => []
  obj <| [("model", toJson model.id), ("input", toJson (responsesInput model messages)), ("stream", toJson true)] ++ cacheKey ++
    (if retention == "long" && longOk && !cacheKey.isEmpty then [("prompt_cache_retention", toJson "24h")] else []) ++
    [("store", toJson false)] ++
    (if model.compatBool "supportsMaxOutputTokens" true then [("max_output_tokens", toJson (max maxTokens 16))] else []) ++
    opt "temperature" opts.temperature ++ (if toolJson.isEmpty then [] else [("tools", toJson toolJson)]) ++
    opt "tool_choice" opts.toolChoice ++ reasoning

/-- Stop reason from a terminal response (pi's `finalizeResponse` and `mapStopReason`). -/
def responsesStopReason (response : Json) : StopReason × Option String × Option String :=
  let status := (response.getObjValAs? String "status").toOption
  let reason := ((field? response "incomplete_details").bind (·.getObjValAs? String "reason" |>.toOption))
  let raw := match status, reason with
    | some s, some r => some s!"{s}.{r}"
    | s, _ => s
  match status, reason with
  | some "incomplete", some "max_output_tokens" => (.length, none, raw)
  | some "incomplete", some r => (.error, some s!"Response incomplete: {r}", raw)
  | some "incomplete", none => (.error, some "Response incomplete without a provider reason", raw)
  | some "failed", _ | some "cancelled", _ => (.error, none, raw)
  | _, _ => (.stop, none, raw)

def responsesUsage (u : Json) : Usage :=
  let n (j : Json) (k : String) := (j.getObjValAs? Nat k).toOption.getD 0
  let inDetails := (field? u "input_tokens_details").getD (obj [])
  let cached := n inDetails "cached_tokens"
  let cacheWrite := n inDetails "cache_write_tokens"
  { input := n u "input_tokens" - cached - cacheWrite, output := n u "output_tokens", cacheRead := cached, cacheWrite,
    reasoning := some (n ((field? u "output_tokens_details").getD (obj [])) "reasoning_tokens"), totalTokens := n u "total_tokens" }

private inductive Slot where
  | thinking (index : Nat)
  | text (index : Nat)
  | tool (index : Nat)

/-- pi's Responses stream function. -/
def openaiResponsesStream : StreamFn := fun model messages opts signal onEvent => do
  let p ← Partial.new model onEvent
  runProvider model p signal do
    let key ← IO.ofExcept ((requireApiKey model opts).mapError IO.userError)
    let retention ← cacheRetention opts
    let affinity := match opts.sessionId with
      | some sid => if retention == "none" then #[] else
          let format := (model.compatString "sessionAffinityFormat").getD
            (if model.provider == "openrouter" || hasSub model.baseUrl "openrouter.ai" then "openrouter" else "openai")
          if format == "openrouter" then #[("x-session-id", sid)]
          else if format == "openai-nosession" then #[("x-client-request-id", sid)]
          else #[("session-id", sid), ("x-client-request-id", sid)]
      | none => #[]
    let opencode := if (model.provider == "opencode" || model.provider == "opencode-go") then
      (opts.sessionId.map fun sid => #[("x-opencode-session", sid)]).getD #[] else #[]
    let headers := mergeHeaders [#[("User-Agent", ← userAgent), ("Accept", "application/json"),
      ("Authorization", s!"Bearer {key}")], model.headers, affinity, opencode, opts.headers, #[("Content-Type", "application/json")]]
    let slots ← IO.mkRef (#[] : Array (Nat × Slot))
    let terminal ← IO.mkRef false
    let finished ← IO.mkRef (#[] : Array Nat)
    let slotFor (outputIndex : Nat) : IO (Option Slot) := do
      return ((← slots.get).find? (·.1 == outputIndex)).map (·.2)
    let createSlot (outputIndex : Nat) (item : Json) : IO (Option Slot) := do
      let slot ← match str item "type" with
        | "reasoning" => do pure (some (Slot.thinking (← p.open (.thinking ""))))
        | "message" => do pure (some (Slot.text (← p.open (.text ""))))
        | "function_call" => do
          let i ← p.open (.toolCall s!"{str item "call_id"}|{str item "id"}" (str item "name") (obj []))
          let initial := str item "arguments"
          unless initial.isEmpty do p.appendArgs i initial
          pure (some (Slot.tool i))
        | _ => pure none
      if let some s := slot then slots.modify (·.push (outputIndex, s))
      return slot
    let handle (_ : String) (ev : Json) : IO Unit := do
      let outputIndex := (ev.getObjValAs? Nat "output_index").toOption.getD 0
      match str ev "type" with
      | "response.output_item.added" => discard <| createSlot outputIndex ((field? ev "item").getD (obj []))
      | "response.reasoning_summary_text.delta" | "response.reasoning_text.delta" =>
        if let some (.thinking i) ← slotFor outputIndex then p.appendThinking i (str ev "delta")
      | "response.reasoning_summary_part.done" =>
        if let some (.thinking i) ← slotFor outputIndex then p.appendThinking i "\n\n"
      | "response.output_text.delta" | "response.refusal.delta" =>
        if let some (.text i) ← slotFor outputIndex then p.appendText i (str ev "delta")
      | "response.function_call_arguments.delta" =>
        if let some (.tool i) ← slotFor outputIndex then p.appendArgs i (str ev "delta")
      | "response.function_call_arguments.done" =>
        if let some (.tool i) ← slotFor outputIndex then
          let full := str ev "arguments"
          let have_ ← p.rawArgs i
          if full.startsWith have_ && full.length > have_.length then p.appendArgs i (full.drop have_.length).toString
          else if !full.startsWith have_ then p.args.modify fun xs => (xs.filter (·.1 != i)).push (i, full)
      | "response.output_item.done" =>
        let item := (field? ev "item").getD (obj [])
        let slot ← match ← slotFor outputIndex with
          | some s => pure (some s)
          | none => createSlot outputIndex item
        match slot, str item "type" with
        | some (.thinking i), "reasoning" =>
          let join (k : String) := "\n\n".intercalate (((item.getObjValAs? (Array Json) k).toOption.getD #[]).map (str · "text")).toList
          p.modifyBlock i fun
            | .thinking acc _ r =>
              let t := if !(join "summary").isEmpty then join "summary" else if !(join "content").isEmpty then join "content" else acc
              .thinking t item.compress r
            | b => b
          p.emit "thinking_end" (some i)
        | some (.text i), "message" =>
          let t := String.join (((item.getObjValAs? (Array Json) "content").toOption.getD #[]).map fun c =>
            if str c "type" == "output_text" then str c "text" else str c "refusal").toList
          p.modifyBlock i fun _ => .text t
          p.emit "text_end" (some i)
        | some (.tool i), "function_call" =>
          let full := str item "arguments"
          unless full.isEmpty do p.args.modify fun xs => (xs.filter (·.1 != i)).push (i, full)
          let (args, err) := parseToolArguments (← p.rawArgs i)
          p.modifyBlock i fun | .toolCall id name _ _ => .toolCall id name args err | b => b
          finished.modify (·.push i)
          p.emit "toolcall_end" (some i)
        | _, _ => pure ()
        slots.modify (·.filter (·.1 != outputIndex))
      | "response.completed" | "response.incomplete" =>
        terminal.set true
        let response := (field? ev "response").getD (obj [])
        if let some u := field? response "usage" then
          if u != .null then p.ref.modify fun m => { m with usage := responsesUsage u }
        let (stopReason, err, raw) := responsesStopReason response
        let hasCalls := !(← p.ref.get).toolCalls.isEmpty
        let stopReason := if stopReason == .stop && hasCalls then .toolUse else stopReason
        p.ref.modify fun m => { m with stopReason, errorMessage := err, rawStopReason := raw }
      | "response.failed" =>
        terminal.set true
        let response := (field? ev "response").getD (obj [])
        let msg := match field? response "error" with
          | some e => if e == .null then none else some s!"{(e.getObjValAs? String "code").toOption.getD "unknown"}: {(e.getObjValAs? String "message").toOption.getD "no message"}"
          | none => none
        let msg := msg <|> (((field? response "incomplete_details").bind (·.getObjValAs? String "reason" |>.toOption)).map
          (s!"incomplete: " ++ ·))
        throw <| IO.userError (msg.getD "Unknown error (no error details in response)")
      | "error" => throw <| IO.userError s!"Error Code {str ev "code"}: {str ev "message"}"
      | _ => pure ()
    let pref := if model.provider == "openai" then "OpenAI API error" else s!"{model.provider} API error"
    streamSse (joinUrl model.baseUrl "/responses") headers (responsesBody model messages opts retention) opts.timeoutSeconds
      signal handle (errorPrefix := some pref) (onStart := p.emit "start")
    unless ← terminal.get do throw <| IO.userError "OpenAI Responses stream ended before a terminal response event"
    let m ← p.ref.get
    if m.stopReason == .toolUse then
      for (c, i) in m.content.zipIdx do
        if let .toolCall id name _ _ := c then
          unless (← finished.get).contains i do
            throw <| IO.userError s!"OpenAI Responses stream completed with an unfinished tool call: {name} ({id})"

end LeanAgent
