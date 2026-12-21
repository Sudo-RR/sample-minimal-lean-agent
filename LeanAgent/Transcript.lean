-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Core

/-! Transcript helpers ported from pi (`packages/ai/src/utils/transcript.ts`). System messages
carry the prompt and tool declarations; replaying them in order yields the current state. -/
namespace LeanAgent

/-- pi's `getCurrentTools`: removals delete, additions replace in place or append. -/
def currentTools (messages : Array Message) : Array Tool := Id.run do
  let mut tools : Array Tool := #[]
  for m in messages do
    if let .system s := m then
      for name in s.toolsRemoved do
        tools := tools.filter (·.name != name)
      for t in s.toolsAdded do
        match tools.findIdx? (·.name == t.name) with
        | some i => tools := tools.set! i t
        | none => tools := tools.push t
  return tools

structure ToolStateChanges where
  added : Array Tool := #[]
  removed : Array String := #[]

def ToolStateChanges.isEmpty (c : ToolStateChanges) : Bool := c.added.isEmpty && c.removed.isEmpty

/-- pi's `getToolStateChanges`: a changed definition is a removal followed by an addition. -/
def toolStateChanges (previous current : Array Tool) : ToolStateChanges where
  added := current.filter fun t => match previous.find? (·.name == t.name) with
    | some p => !p.sameDeclaration t
    | none => true
  removed := (previous.filter fun t => match current.find? (·.name == t.name) with
    | some c => !t.sameDeclaration c
    | none => true).map (·.name)

/-- Sections after replaying every system message: later values replace, `none` removes. -/
def currentSections (messages : Array Message) : Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  for m in messages do
    if let .system s := m then
      for (k, v) in s.sections do
        match v with
        | some text => match out.findIdx? (·.1 == k) with
          | some i => out := out.set! i (k, text)
          | none => out := out.push (k, text)
        | none => out := out.filter (·.1 != k)
  return out

/-- pi's `getCurrentSystemMessage`: later `content` is appended to the base prompt, and the
replayed sections follow it (rendered, as pi's `getSystemMessageText`). -/
def currentSystemMessage (messages : Array Message) : Option SystemMessage :=
  let systems := messages.filterMap fun | .system s => some s | _ => none
  let tools := currentTools messages
  if systems.isEmpty && tools.isEmpty then none
  else
    let parts := (systems.filterMap fun s => if s.content.isEmpty then none else some s.content) ++
      ((currentSections messages).map (·.2)).filter (!·.isEmpty)
    some { content := "\n\n".intercalate parts.toList, toolsAdded := tools,
           timestamp := (systems[0]?.map (·.timestamp)).getD 0 }

/-- The current system state as one system message that keeps its structure, as pi's
`getCurrentSystemMessage` stores it in a compaction entry: the base `content` of every system
message, the replayed sections by name, and the current tools. Replaying it alone gives the same
sections and tools as replaying `messages`, so a run after a compaction sees its sections as
current and does not send them again. `currentSystemMessage` is the rendered form providers get. -/
def currentSystemSnapshot (messages : Array Message) : Option SystemMessage :=
  let systems := messages.filterMap fun | .system s => some s | _ => none
  let tools := currentTools messages
  if systems.isEmpty && tools.isEmpty then none
  else
    let content := systems.filterMap fun s => if s.content.isEmpty then none else some s.content
    some { content := "\n\n".intercalate content.toList,
           sections := (currentSections messages).map fun (k, v) => (k, some v), toolsAdded := tools,
           timestamp := (systems[0]?.map (·.timestamp)).getD 0 }

/-- pi's `collapseSystemMessages`, for APIs without mid-conversation system messages. -/
def collapseSystemMessages (messages : Array Message) : Array Message :=
  let rest := messages.filter (·.role != "system")
  match currentSystemMessage messages with
  | some head => #[.system head] ++ rest
  | none => rest

/-- pi's `createInitialSystemMessage`. -/
def initialSystemMessage (prompt : String) (tools : Array Tool) : Option Message :=
  if prompt.isEmpty && tools.isEmpty then none
  else some (.system { content := prompt, toolsAdded := tools })

/-- Bedrock's tool-use ID alphabet: `[a-zA-Z0-9_-]`, at most 64 characters. -/
def normalizeToolCallId (id : String) : String :=
  let s := id.map fun c => if c.isAlphanum || c == '_' || c == '-' then c else '_'
  if s.length > 64 then (s.take 64).toString else s

/-! ## Transcript preparation (pi's `transformMessages`) -/

/-- Drop thinking from other models, keep signed or redacted thinking, and close orphaned tool
calls with error results so every call has one. Errored or aborted assistant turns are dropped,
and so is a tool result that does not answer a still-unanswered call of the turn it follows
(pi keeps such results), so every call has exactly one result. -/
def transformMessages (messages : Array Message) (model : Model) (normalize : String → String := id)
    (now : Nat := 0) : Array Message := Id.run do
  let vision := model.input.contains "image"
  let downgrade (content : Array Content) (placeholder : String) : Array Content :=
    if vision then content else content.foldl (init := #[]) fun acc c => match c with
      | .image .. => if acc.back? == some (.text placeholder) then acc else acc.push (.text placeholder)
      | other => acc.push other
  -- First pass: per-message rewrites.
  let mut renamed : Array (String × String) := #[]
  let mut first : Array Message := #[]
  for m in messages do
    match m with
    | .assistant a =>
      let same := a.provider == model.provider && a.api == model.api && a.model == model.id
      let mut content := #[]
      for block in a.content do
        match block with
        | .thinking t sig red =>
          if !same then continue
          if red || !sig.isEmpty then content := content.push block
          else if !t.trimAscii.toString.isEmpty then content := content.push block
        | .toolCall id name args err =>
          let id' := if same then id else normalize id
          if id' != id then renamed := renamed.push (id, id')
          content := content.push (.toolCall id' name args err)
        | b => content := content.push b
      first := first.push (.assistant { a with content })
    | .toolResult r =>
      let id := ((renamed.find? (·.1 == r.toolCallId)).map (·.2)).getD r.toolCallId
      let content := downgrade r.content "(tool image omitted: model does not support images)"
      first := first.push (.toolResult { r with toolCallId := id, content })
    | .user content ts => first := first.push (.user (downgrade content "(image omitted: model does not support images)") ts)
    | other => first := first.push other
  -- Second pass: drop failed turns and synthesize results for orphaned calls.
  let mut out : Array Message := #[]
  let mut pending : Array ToolCallInfo := #[]
  let mut resolved : Array String := #[]
  let mut held : Array Message := #[]
  let flush (out : Array Message) (pending : Array ToolCallInfo) (resolved : Array String) (held : Array Message) :=
    let missing := pending.foldl (init := #[]) fun acc c =>
      if resolved.contains c.id || acc.any (·.id == c.id) then acc else acc.push c
    let synthetic := missing.map fun c =>
      Message.toolResult { toolCallId := c.id, toolName := c.name, content := #[.text "No result provided"],
                           isError := true, timestamp := now }
    out ++ synthetic ++ held
  for m in first do
    match m with
    | .assistant a =>
      out := flush out pending resolved held
      pending := #[]; resolved := #[]; held := #[]
      if a.stopReason == .error || a.stopReason == .aborted then continue
      out := out.push m
      pending := a.content.filterMap fun
        | .toolCall id name args err => some { id, name, arguments := args, argumentsError := err }
        | _ => none
    | .toolResult r =>
      if pending.any (·.id == r.toolCallId) && !resolved.contains r.toolCallId then
        out := out.push m
        resolved := resolved.push r.toolCallId
    | .user .. =>
      out := flush out pending resolved held
      pending := #[]; resolved := #[]; held := #[]
      out := out.push m
    | .system .. =>
      if pending.any (!resolved.contains ·.id) then held := held.push m else out := out.push m
  return flush out pending resolved held

end LeanAgent
