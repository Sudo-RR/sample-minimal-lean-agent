-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Session
import LeanAgent.Catalog

/-! Compaction, ported from pi (`packages/coding-agent/src/core/compaction/compaction.ts` and
`utils.ts`), MIT; see THIRD-PARTY-LICENSES. When the context nears the model's window, older history
is summarized with pi's prompts into a `compaction` session entry; recent messages are kept. -/
namespace LeanAgent
open Lean

structure CompactionSettings where
  enabled : Bool := true
  reserveTokens : Nat := 16384
  keepRecentTokens : Nat := 20000

def compactionSettings (s : Settings) (model : Model) : CompactionSettings :=
  let base := (s.get? "compaction").getD (obj [])
  let override := ((field? base "modelOverrides").bind (field? · s!"{model.provider}/{model.id}")).getD (obj [])
  let n (k : String) (d : Nat) := ((override.getObjValAs? Nat k).toOption <|> (base.getObjValAs? Nat k).toOption).getD d
  { enabled := (base.getObjValAs? Bool "enabled").toOption.getD true,
    reserveTokens := n "reserveTokens" 16384, keepRecentTokens := n "keepRecentTokens" 20000 }

/-! ## Token estimates (`chars / 4`) -/

private def chars (content : Array Content) : Nat :=
  content.foldl (init := 0) fun n c => n + match c with
    | .text t => t.length | .image .. => 4800 | .thinking t _ _ => t.length
    | .toolCall _ name args _ => name.length + args.compress.length

def Message.compactionTokens : Message → Nat
  | .system s => (s.content.length + (if s.toolsAdded.isEmpty then 0 else (toJson s.toolsAdded).compress.length) + 3) / 4
  | .user c _ => (chars c + 3) / 4
  | .assistant a => (chars a.content + 3) / 4
  | .toolResult r => (chars r.content + 3) / 4

def Usage.contextTokens (u : Usage) : Nat :=
  if u.totalTokens > 0 then u.totalTokens else u.input + u.output + u.cacheRead + u.cacheWrite

/-- The last successful response's usage plus estimates for later messages. -/
def compactionContextTokens (messages : Array Message) : Nat := Id.run do
  let mut anchor := none
  for (m, i) in messages.zipIdx do
    if let .assistant a := m then
      if a.stopReason != .aborted && a.stopReason != .error && a.usage.contextTokens > 0 then anchor := some (i, a.usage.contextTokens)
  let sum (xs : Array Message) := xs.foldl (fun n m => n + m.compactionTokens) 0
  return match anchor with
    | some (i, used) => used + sum (messages.extract (i + 1) messages.size)
    | none => sum messages

def shouldCompact (tokens contextWindow : Nat) (s : CompactionSettings) : Bool :=
  s.enabled && contextWindow > 0 && tokens + s.reserveTokens > contextWindow

private def lowerHas (s part : String) : Bool := (s.toLower.splitOn part).length > 1

/-- pi's `isContextOverflow` patterns (a subset of `OVERFLOW_PATTERNS`). -/
def isContextOverflow (m : AssistantMessage) (contextWindow : Nat) : Bool :=
  let err := (m.errorMessage.getD "")
  let throttled := err.toLower.startsWith "throttling error:" || err.toLower.startsWith "service unavailable:" ||
    lowerHas err "rate limit" || lowerHas err "too many requests"
  let patterns := ["prompt is too long", "prompt too long", "request_too_large", "exceeds the context window", "context length exceeded",
    "context_length_exceeded", "maximum context length", "reduce the length of the messages", "too many tokens",
    "token limit exceeded", "input is too long", "exceeds the maximum number of tokens", "context window"]
  (m.stopReason == .error && !throttled && (patterns.any (lowerHas err ·) || err.startsWith "413")) ||
  (contextWindow > 0 && m.stopReason == .stop && m.usage.input + m.usage.cacheRead > contextWindow) ||
  (contextWindow > 0 && m.stopReason == .length && m.usage.output == 0 &&
    (m.usage.input + m.usage.cacheRead) * 100 ≥ 99 * contextWindow)

/-! ## Preparing a compaction -/

private def isCutRole (m : Message) : Bool := m.role == "user" || m.role == "assistant"
private def isTurnStart (m : Message) : Bool := m.role == "user"

structure CompactionPlan where
  firstKeptEntryId : String
  messagesToSummarize : Array Message
  turnPrefix : Array Message
  isSplitTurn : Bool
  tokensBefore : Nat
  previousSummary : Option String
  readFiles : Array String
  modifiedFiles : Array String

private def fileOps (msgs : Array Message) : Array String × Array String := Id.run do
  let mut read := #[]
  let mut edited := #[]
  for m in msgs do
    if let .assistant a := m then
      for c in a.content do
        if let .toolCall _ name args _ := c then
          if let some path := (args.getObjValAs? String "path").toOption then
            if name == "read" then read := read.push path
            else if name == "write" || name == "edit" then edited := edited.push path
  return (read, edited)

private def sortDedup (xs : Array String) : Array String := (xs.toList.eraseDups.mergeSort (· ≤ ·)).toArray

/-- pi's `prepareCompaction` and `findProjectedCutPoint` over the branch's projected entries. -/
def prepareCompaction (path : Array Entry) (s : CompactionSettings) : Option CompactionPlan := do
  let last ← path.back?
  if last.type == "compaction" then none
  let projected := projectEntries path
  let prevIdx := projected.findIdx? fun (e, ms) => e.type == "compaction" && !ms.isEmpty
  let previous := prevIdx.bind fun i => (projected[i]!.1.json.getObjValAs? String "summary").toOption
  let start := prevIdx.map (· + 1) |>.getD 0
  let stop := projected.size
  let allMsgs := projected.flatMap (·.2)
  let tokensBefore := compactionContextTokens allMsgs
  let cutPoints := (List.range stop).filter fun i => i ≥ start && projected[i]!.1.type != "compaction" &&
    projected[i]!.2.any isCutRole
  let first ← cutPoints.head?
  let mut cut := first
  let mut acc := 0
  for i in (List.range stop).reverse do
    if i < start then break
    let t := projected[i]!.2.foldl (fun n m => n + m.compactionTokens) 0
    if t == 0 then continue
    acc := acc + t
    if acc ≥ s.keepRecentTokens then
      cut := (cutPoints.find? (· ≥ i)).getD (cutPoints.getLast?.getD first)
      break
  -- Absorb metadata entries just before the cut.
  while cut > start && projected[cut - 1]!.1.type != "compaction" && projected[cut - 1]!.2.isEmpty do
    cut := cut - 1
  let startsTurn := projected[cut]!.1.type != "compaction" && projected[cut]!.2.any isTurnStart
  let turnStart := if startsTurn then none else
    ((List.range (cut + 1)).reverse.find? fun j => j ≥ start && projected[j]!.2.any isTurnStart)
  let split := !startsTurn && turnStart.isSome
  let historyEnd := if split then turnStart.get! else cut
  let gather (a b : Nat) := (projected.extract a b).flatMap fun (e, ms) =>
    if e.type == "compaction" then #[] else ms.filter (·.role != "system")
  let toSummarize := gather start historyEnd
  let prefix_ := if split then gather turnStart.get! cut else #[]
  if toSummarize.isEmpty && prefix_.isEmpty then none
  let (r1, e1) := fileOps (toSummarize ++ prefix_)
  let (r0, e0) := match prevIdx with
    | some i =>
      let d := (field? projected[i]!.1.json "details").getD (obj [])
      (((d.getObjValAs? (Array String) "readFiles").toOption.getD #[]), ((d.getObjValAs? (Array String) "modifiedFiles").toOption.getD #[]))
    | none => (#[], #[])
  let modified := sortDedup (e0 ++ e1)
  let readFiles := sortDedup ((r0 ++ r1).filter (!modified.contains ·))
  return { firstKeptEntryId := projected[cut]!.1.id, messagesToSummarize := toSummarize, turnPrefix := prefix_,
           isSplitTurn := split, tokensBefore, previousSummary := previous, readFiles, modifiedFiles := modified }

/-! ## Summarization -/

def summarizationSystemPrompt :=
  "You are a context summarization assistant. Your task is to read a conversation between a user and an AI assistant, then produce a structured summary following the exact format specified.\n\nDo NOT continue the conversation. Do NOT respond to any questions in the conversation. ONLY output the structured summary."

def summarizationPrompt := "The messages above are a conversation to summarize. Create a structured context checkpoint summary that another LLM will use to continue the work.

Use this EXACT format:

## Goal
[What is the user trying to accomplish? Can be multiple items if the session covers different tasks.]

## Constraints & Preferences
- [Any constraints, preferences, or requirements mentioned by user]
- [Or \"(none)\" if none were mentioned]

## Progress
### Done
- [x] [Completed tasks/changes]

### In Progress
- [ ] [Current work]

### Blocked
- [Issues preventing progress, if any]

## Key Decisions
- **[Decision]**: [Brief rationale]

## Next Steps
1. [Ordered list of what should happen next]

## Critical Context
- [Any data, examples, or references needed to continue]
- [Or \"(none)\" if not applicable]

Keep each section concise. Preserve exact file paths, function names, and error messages."

def updateSummarizationPrompt := "The messages above are NEW conversation messages to incorporate into the existing summary provided in <previous-summary> tags.

Update the existing structured summary with new information. RULES:
- PRESERVE all existing information from the previous summary
- ADD new progress, decisions, and context from the new messages
- UPDATE the Progress section: move items from \"In Progress\" to \"Done\" when completed
- UPDATE \"Next Steps\" based on what was accomplished
- PRESERVE exact file paths, function names, and error messages
- If something is no longer relevant, you may remove it

Use this EXACT format:

## Goal
[Preserve existing goals, add new ones if the task expanded]

## Constraints & Preferences
- [Preserve existing, add new ones discovered]

## Progress
### Done
- [x] [Include previously done items AND newly completed items]

### In Progress
- [ ] [Current work - update based on progress]

### Blocked
- [Current blockers - remove if resolved]

## Key Decisions
- **[Decision]**: [Brief rationale] (preserve all previous, add new)

## Next Steps
1. [Update based on current state]

## Critical Context
- [Preserve important context, add new if needed]

Keep each section concise. Preserve exact file paths, function names, and error messages."

def turnPrefixPrompt := "The messages above are earlier context from an ongoing conversation. Later messages are stored separately and do not need to be reconstructed.

Create a concise checkpoint of the user's request and the progress shown above. This checkpoint will be placed before the later messages so the conversation can continue with the necessary context.

## Original Request
[What did the user ask for?]

## Progress So Far
- [Key decisions and work completed in these messages]

## Context Needed to Continue
- [Information from these messages needed to understand the later work]

Only summarize information explicitly present above. Do not infer or recreate later messages."

/-- pi's `serializeConversation`. -/
def serializeConversation (msgs : Array Message) : String :=
  let parts := msgs.toList.flatMap fun m => match m with
    | .user c _ =>
      let t := String.join (c.filterMap fun | .text t => some t | _ => none).toList
      if t.isEmpty then [] else [s!"[User]: {t}"]
    | .assistant a =>
      let calls := a.content.filterMap fun
        | .toolCall _ name args _ => some s!"{name}({", ".intercalate (match args with
            | .obj kvs => kvs.toList.map fun (k, v) => s!"{k}={v.compress}" | _ => [])})"
        | _ => none
      let texts := a.content.filterMap fun | .text t => some t | _ => none
      (if texts.isEmpty then [] else [s!"[Assistant]: {"\n".intercalate texts.toList}"]) ++
        (if calls.isEmpty then [] else [s!"[Assistant tool calls]: {"; ".intercalate calls.toList}"])
    | .toolResult r =>
      let t := String.join (r.content.filterMap fun | .text t => some t | _ => none).toList
      if t.isEmpty then [] else
        let shown := if t.length > 2000 then (t.take 2000).toString ++ s!"\n\n[... {t.length - 2000} more characters truncated]" else t
        [s!"[Tool result]: {shown}"]
    | .system _ => []
  "\n\n".intercalate parts

def formatFileOperations (readFiles modifiedFiles : Array String) : String :=
  let sections := (if readFiles.isEmpty then [] else [s!"<read-files>\n{"\n".intercalate readFiles.toList}\n</read-files>"]) ++
    (if modifiedFiles.isEmpty then [] else [s!"<modified-files>\n{"\n".intercalate modifiedFiles.toList}\n</modified-files>"])
  if sections.isEmpty then "" else "\n\n" ++ "\n\n".intercalate sections

/-- One summarization request; pi sends no output cap and disables caching. -/
def summarize (streamFn : StreamFn) (model : Model) (options : StreamOptions) (prompt : String) (label : String)
    (signal : AbortSignal) : IO (String × Usage) := do
  let msgs := #[Message.system { content := summarizationSystemPrompt }, .user #[.text prompt] (← nowMs)]
  let opts := { options with maxTokens := none, cacheRetention := some "none", sessionId := some (← uuidv7), toolChoice := none }
  let m ← streamFn model msgs opts signal fun _ => pure ()
  if m.stopReason == .error || m.stopReason == .aborted then
    throw <| IO.userError s!"{label} failed: {m.errorMessage.getD "Unknown error"}"
  if m.stopReason == .length then
    throw <| IO.userError s!"{label} failed: generation hit the token cap and the summary is incomplete"
  unless m.toolCalls.isEmpty do throw <| IO.userError s!"{label} attempted to call a tool"
  return (contentText m.content, m.usage)

structure CompactionResult where
  summary : String
  firstKeptEntryId : String
  tokensBefore : Nat
  readFiles : Array String
  modifiedFiles : Array String
  usage : Usage

/-- pi's `compact`: summarize the history (updating a previous summary), plus a split turn's prefix. -/
def runCompaction (plan : CompactionPlan) (streamFn : StreamFn) (model : Model) (options : StreamOptions)
    (custom : Option String) (signal : AbortSignal) : IO CompactionResult := do
  let focus := match custom with
    | some c => if c.isEmpty then "" else s!"\n\nAdditional focus: {c}"
    | none => ""
  let history : IO (String × Usage) := do
    let base := (if plan.previousSummary.isSome then updateSummarizationPrompt else summarizationPrompt) ++ focus
    let prompt := s!"<conversation>\n{serializeConversation plan.messagesToSummarize}\n</conversation>\n\n" ++
      ((plan.previousSummary.map fun p => s!"<previous-summary>\n{p}\n</previous-summary>\n\n").getD "") ++ base
    summarize streamFn model options prompt "Summarization" signal
  let (summary, usage) ← if plan.isSplitTurn && !plan.turnPrefix.isEmpty then do
      let (historyText, historyUsage) ← if plan.messagesToSummarize.isEmpty then
          pure (plan.previousSummary.getD "No prior history.", ({} : Usage)) else history
      let prompt := s!"# Conversation\n{serializeConversation plan.turnPrefix}\n\n# Instructions\n{turnPrefixPrompt}{focus}"
      let (prefixText, prefixUsage) ← summarize streamFn model options prompt "Turn prefix summarization" signal
      let combined : Usage := {
        input := prefixUsage.input + historyUsage.input, output := prefixUsage.output + historyUsage.output
        cacheRead := prefixUsage.cacheRead + historyUsage.cacheRead, cacheWrite := prefixUsage.cacheWrite + historyUsage.cacheWrite
        totalTokens := prefixUsage.totalTokens + historyUsage.totalTokens
        cost := { prefixUsage.cost with total := prefixUsage.cost.total + historyUsage.cost.total } }
      pure (historyText ++ "\n\n---\n\n**Turn Context (split turn):**\n\n" ++ prefixText, combined)
    else history
  return { summary := summary ++ formatFileOperations plan.readFiles plan.modifiedFiles, firstKeptEntryId := plan.firstKeptEntryId,
           tokensBefore := plan.tokensBefore, readFiles := plan.readFiles, modifiedFiles := plan.modifiedFiles, usage }

/-- Append the compaction entry, with a snapshot of the replayed system message (pi's `appendCompaction`).
The snapshot keeps the sections by name (`currentSystemSnapshot`). A rendered snapshot folded them
into `content`, so the next run found no current sections and sent all of them again. -/
def SessionManager.appendCompaction (mgr : SessionManager) (r : CompactionResult) : IO Entry := do
  let s ← mgr.get
  let system := currentSystemSnapshot s.contextMessages
  mgr.append "compaction" <| [("summary", toJson r.summary), ("firstKeptEntryId", toJson r.firstKeptEntryId),
    ("tokensBefore", toJson r.tokensBefore),
    ("details", obj [("readFiles", toJson r.readFiles), ("modifiedFiles", toJson r.modifiedFiles)]),
    ("usage", toJson r.usage), ("fromHook", toJson false)] ++
    ((system.map fun sys => [("systemMessage", toJson (Message.system { sys with timestamp := 0 }))]).getD [])

end LeanAgent
