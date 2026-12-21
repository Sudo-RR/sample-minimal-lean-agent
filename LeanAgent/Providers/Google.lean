-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Providers.Common

/-! Google Generative AI (Gemini), ported from pi (`packages/ai/src/api/google-generative-ai.ts` and
`google-shared.ts`), MIT; see THIRD-PARTY-LICENSES. API keys (`GEMINI_API_KEY`) only; strict tool
sampling is not ported. -/
namespace LeanAgent
open Lean

private def hasSub (s part : String) : Bool := (s.splitOn part).length > 1

/-- Gemini major version from `gemini-<n>` or `gemini-live-<n>`, if any. -/
def geminiMajor (id : String) : Option Nat :=
  let lower := id.toLower
  let rest := ((lower.dropPrefix? "gemini-live-").map (·.toString)) <|> ((lower.dropPrefix? "gemini-").map (·.toString))
  rest.bind fun r => (r.takeWhile Char.isDigit).toString.toNat?

/-- Models configured by thinking level rather than a token budget. -/
def usesGoogleThinkingLevel (id : String) : Bool :=
  let lower := id.toLower
  let gemini3 := ["gemini-3-pro", "gemini-3-flash"].any (hasSub lower ·) ||
    ((lower.splitOn "gemini-3.").length > 1 && (hasSub lower "-pro" || hasSub lower "-flash"))
  gemini3 || (geminiMajor id).any (· ≥ 4) || lower == "gemini-flash-latest" || lower == "gemini-flash-lite-latest" ||
    hasSub lower "gemma4" || hasSub lower "gemma-4"

def requiresToolCallId (id : String) : Bool :=
  id.startsWith "claude-" || id.startsWith "gpt-oss-" || (geminiMajor id).any (· ≥ 3)

private def isBase64Signature (s : String) : Bool :=
  !s.isEmpty && s.length % 4 == 0 && s.all (fun c => c.isAlphanum || c == '+' || c == '/' || c == '=')

/-- pi's `rewriteConstAsEnum`: Gemini rejects `const`, so scalar `const` becomes a one-value `enum`. -/
partial def rewriteConstAsEnum : Json → Json
  | .arr xs => .arr (xs.map rewriteConstAsEnum)
  | .obj kvs =>
    let j := Json.obj kvs
    let kvs' := kvs.toList.map fun (k, v) => (k, rewriteConstAsEnum v)
    match field? j "const", field? j "enum" with
    | some c@(.str _), none | some c@(.num _), none =>
      obj ((kvs'.filter (·.1 != "const")) ++ [("enum", toJson #[c])])
    | _, _ => obj kvs'
  | v => v

/-- The resolved thinking level (`minimal`..`high`) for a clamped pi level. -/
def googleThinkingLevel (model : Model) (level : String) : Except String String := do
  let mapped := field? model.thinkingLevelMap level
  let value := match mapped with | some (.str v) => v.toLower | _ => level
  if ["minimal", "low", "medium", "high"].contains value then return value
  throw s!"Unsupported Google thinking level mapping for {model.provider}/{model.id}: {level} -> {(mapped.map (·.compress)).getD "undefined"}"

private def thinkingBudget (id level : String) : Int :=
  let pick (b : List Nat) : Int := match level with
    | "minimal" => b[0]! | "low" => b[1]! | "medium" => b[2]! | _ => b[3]!
  if hasSub id "2.5-pro" then pick [128, 2048, 8192, 32768]
  else if hasSub id "2.5-flash-lite" then pick [512, 2048, 8192, 24576]
  else if hasSub id "2.5-flash" then pick [128, 2048, 8192, 24576]
  else -1

/-- The `contents` array (pi's `convertMessages`). -/
def geminiContents (model : Model) (messages : Array Message) : Array Json := Id.run do
  let normalize (id : String) := if requiresToolCallId model.id then (sanitizeIdPart id |>.take 64).toString else id
  let msgs := transformMessages (collapseSystemMessages messages) model normalize
  let msgs := if msgs[0]?.map (·.role) == some "system" then msgs.extract 1 msgs.size else msgs
  let withIds := requiresToolCallId model.id
  let multimodalResponses := (geminiMajor model.id).all (· ≥ 3)
  let mut out : Array Json := #[]
  for m in msgs do
    match m with
    | .user content _ =>
      let parts := content.filterMap fun
        | .text t => some (obj [("text", toJson t)])
        | .image data mime => some (obj [("inlineData", obj [("mimeType", toJson mime), ("data", toJson data)])])
        | _ => none
      unless parts.isEmpty do out := out.push (obj [("role", toJson "user"), ("parts", toJson parts)])
    | .assistant a =>
      let same := a.provider == model.provider && a.model == model.id
      let sig (s : String) : List (String × Json) := if same && isBase64Signature s then [("thoughtSignature", toJson s)] else []
      let parts := a.content.filterMap fun
        | .text t => if t.trimAscii.isEmpty then none else some (obj [("text", toJson t)])
        | .thinking t s _ =>
          if same then
            if t.trimAscii.isEmpty && (sig s).isEmpty then none
            else some (obj ([("thought", toJson true), ("text", toJson t)] ++ sig s))
          else if t.trimAscii.isEmpty then none else some (obj [("text", toJson t)])
        | .toolCall id name args _ => some (obj [("functionCall", obj <| [("name", toJson name), ("args", args)] ++
            (if withIds then [("id", toJson id)] else []))])
        | _ => none
      unless parts.isEmpty do out := out.push (obj [("role", toJson "model"), ("parts", toJson parts)])
    | .toolResult r =>
      let text := "\n".intercalate (r.content.filterMap fun | .text t => some t | _ => none).toList
      let images := if model.input.contains "image" then
        r.content.filterMap fun | .image data mime => some (obj [("inlineData", obj [("mimeType", toJson mime), ("data", toJson data)])]) | _ => none
        else #[]
      let value := if !text.trimAscii.isEmpty then text else if !images.isEmpty then "(see attached image)" else ""
      let response := if r.isError then obj [("error", toJson value)] else obj [("output", toJson value)]
      let part := obj [("functionResponse", obj <| [("name", toJson r.toolName), ("response", response)] ++
        (if !images.isEmpty && multimodalResponses then [("parts", toJson images)] else []) ++
        (if withIds then [("id", toJson r.toolCallId)] else []))]
      -- Consecutive results share one user turn.
      let appendable := match out.back? with
        | some last => str last "role" == "user" &&
            (((last.getObjValAs? (Array Json) "parts").toOption.getD #[]).any fun p => (field? p "functionResponse").isSome)
        | none => false
      if appendable then
        let last := out.back!
        let parts := (last.getObjValAs? (Array Json) "parts").toOption.getD #[]
        out := out.pop.push (last.setObjVal! "parts" (toJson (parts.push part)))
      else out := out.push (obj [("role", toJson "user"), ("parts", toJson #[part])])
      if !images.isEmpty && !multimodalResponses then
        out := out.push (obj [("role", toJson "user"), ("parts", toJson (#[obj [("text", toJson "Tool result image:")]] ++ images))])
    | .system _ => pure ()
  return out

def geminiBody (model : Model) (messages : Array Message) (opts : StreamOptions) : Except String Json := do
  let collapsed := collapseSystemMessages messages
  let systemText := match collapsed[0]? with | some (.system s) => s.content | _ => ""
  let tools := currentTools collapsed
  let level := (opts.reasoning.map model.clampThinkingLevel).filter (· != "off")
  let thinking ← if !model.reasoning then pure [] else match level with
    | some l => do
      let resolved ← googleThinkingLevel model l
      if usesGoogleThinkingLevel model.id then
        pure [("thinkingConfig", obj [("includeThoughts", toJson true), ("thinkingLevel", toJson resolved.toUpper)])]
      else pure [("thinkingConfig", obj [("includeThoughts", toJson true), ("thinkingBudget", toJson (thinkingBudget model.id resolved))])]
    | none =>
      if !usesGoogleThinkingLevel model.id then pure [("thinkingConfig", obj [("thinkingBudget", toJson 0)])]
      else
        let fallback := model.clampThinkingLevel "off"
        if fallback == "off" then pure [("thinkingConfig", obj [("thinkingBudget", toJson 0)])]
        else pure [("thinkingConfig", obj [("thinkingLevel", toJson (← googleThinkingLevel model fallback).toUpper)])]
  let maxTokens := clampMaxTokens model messages (opts.maxTokens.getD model.maxTokens)
  let generation := opt "temperature" opts.temperature ++ [("maxOutputTokens", toJson maxTokens)] ++ thinking
  let mode := if tools.isEmpty then none else match opts.toolChoice with
    | some "none" => some "NONE" | some "any" => some "ANY" | some "auto" => some "AUTO" | _ => none
  return obj <| [("contents", toJson (geminiContents model messages))] ++
    (if systemText.isEmpty then [] else [("systemInstruction", obj [("role", toJson "user"), ("parts", toJson #[obj [("text", toJson systemText)]])])]) ++
    (if tools.isEmpty then [] else [("tools", toJson #[obj [("functionDeclarations", toJson (tools.map fun t =>
      obj [("name", toJson t.name), ("description", toJson t.description), ("parametersJsonSchema", rewriteConstAsEnum t.parameters)]))]])]) ++
    ((mode.map fun m => [("toolConfig", obj [("functionCallingConfig", obj [("mode", toJson m)])])]).getD []) ++
    [("generationConfig", obj generation)]

def geminiStopReason (reason : String) : Except String StopReason :=
  if reason == "STOP" then .ok .stop
  else if reason == "MAX_TOKENS" || reason == "CONTINUATION" then .ok .length
  else if ["BLOCKLIST", "PROHIBITED_CONTENT", "SPII", "SAFETY", "IMAGE_SAFETY", "IMAGE_PROHIBITED_CONTENT", "IMAGE_RECITATION",
    "IMAGE_OTHER", "RECITATION", "FINISH_REASON_UNSPECIFIED", "OTHER", "LANGUAGE", "MALFORMED_FUNCTION_CALL",
    "UNEXPECTED_TOOL_CALL", "TOO_MANY_TOOL_CALLS", "NO_IMAGE"].contains reason then .ok .error
  else .error s!"Unhandled stop reason: {reason}"

/-- Gemini errors are the JSON body itself, without a status prefix. -/
def geminiHttpError (status : Nat) (body : String) : String :=
  match Json.parse body with
  | .ok j => j.compress
  | .error _ => (obj [("error", obj [("message", toJson body.trimAscii.toString), ("code", toJson status)])]).compress

initialize geminiToolCounter : IO.Ref Nat ← IO.mkRef 0

/-- pi's Gemini stream function. -/
def geminiStream : StreamFn := fun model messages opts signal onEvent => do
  let p ← Partial.new model onEvent
  runProvider model p signal do
    let key ← IO.ofExcept ((requireApiKey model opts).mapError IO.userError)
    let body ← IO.ofExcept ((geminiBody model messages opts).mapError IO.userError)
    let headers := mergeHeaders [#[("User-Agent", ← userAgent)], model.headers, opts.headers,
      #[("Content-Type", "application/json"), ("x-goog-api-key", key)]]
    let base := if model.baseUrl.isEmpty then "https://generativelanguage.googleapis.com/v1beta" else model.baseUrl
    let current ← IO.mkRef (none : Option Nat)
    let closeCurrent : IO Unit := do
      if let some i ← current.get then
        match (← p.ref.get).content[i]? with
        | some (.text ..) => p.emit "text_end" (some i)
        | some (.thinking ..) => p.emit "thinking_end" (some i)
        | _ => pure ()
        current.set none
    let handle (_ : String) (chunk : Json) : IO Unit := do
      let some cand := ((chunk.getObjValAs? (Array Json) "candidates").toOption.getD #[])[0]? | do
        if let some u := field? chunk "usageMetadata" then p.ref.modify fun m => { m with usage := usageOf u }
      for part in (((field? cand "content").bind (·.getObjValAs? (Array Json) "parts" |>.toOption)).getD #[]) do
        if let some text := (part.getObjValAs? String "text").toOption then
          let thought := (part.getObjValAs? Bool "thought").toOption.getD false
          let sig := (part.getObjValAs? String "thoughtSignature").toOption.filter (!·.isEmpty)
          let blocks := (← p.ref.get).content
          let sameKind := match ← current.get with
            | some i => match blocks[i]? with
              | some (.thinking ..) => thought
              | some (.text ..) => !thought
              | _ => false
            | none => false
          unless sameKind do
            closeCurrent
            let i ← p.open (if thought then .thinking "" "" else .text "")
            current.set (some i)
          let some i ← current.get | pure ()
          if thought then
            p.appendThinking i text
            if let some s := sig then p.modifyBlock i fun | .thinking t _ r => .thinking t s r | b => b
          else p.appendText i text
        if let some fc := field? part "functionCall" then
          closeCurrent
          let given := (fc.getObjValAs? String "id").toOption.filter (!·.isEmpty)
          let taken := (← p.ref.get).content.any fun | .toolCall id .. => some id == given | _ => false
          let id ← match given with
            | some g => if taken then pure none else pure (some g)
            | none => pure none
          let id ← match id with
            | some i => pure i
            | none => do
              let n ← geminiToolCounter.modifyGet fun n => (n + 1, n + 1)
              pure s!"{str fc "name"}_{← nowMs}_{n}"
          let args := (field? fc "args").getD (obj [])
          let i ← p.open (.toolCall id (str fc "name") args)
          p.args.modify (·.push (i, args.compress))
          p.emit "toolcall_delta" (some i) (some args.compress)
          p.emit "toolcall_end" (some i)
      if let some r := (cand.getObjValAs? String "finishReason").toOption then
        let s ← IO.ofExcept ((geminiStopReason r).mapError IO.userError)
        let hasCalls := !(← p.ref.get).toolCalls.isEmpty
        let s := if s == .stop && hasCalls then .toolUse else s
        let errorMessage := if s == .error then some s!"Provider stopped with: {r}" else none
        p.ref.modify fun m => { m with stopReason := s, rawStopReason := some r, errorMessage }
      if let some u := field? chunk "usageMetadata" then p.ref.modify fun m => { m with usage := usageOf u }
    streamSse s!"{joinUrl base s!"/models/{model.id}"}:streamGenerateContent?alt=sse" headers body opts.timeoutSeconds signal
      handle (onStart := p.emit "start") (formatError := some geminiHttpError)
    closeCurrent
    if (← p.ref.get).stopReason == .pending then throw <| IO.userError "Google stream ended without a finish reason"
where
  usageOf (u : Json) : Usage :=
    let n (k : String) := (u.getObjValAs? Nat k).toOption.getD 0
    { input := n "promptTokenCount" - n "cachedContentTokenCount"
      output := n "candidatesTokenCount" + n "thoughtsTokenCount"
      cacheRead := n "cachedContentTokenCount", reasoning := some (n "thoughtsTokenCount"), totalTokens := n "totalTokenCount" }

end LeanAgent
