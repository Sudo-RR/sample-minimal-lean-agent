-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Providers
import LeanAgent.Compaction
import LeanAgent.Extensions
import LeanAgent.Resources
import LeanAgent.SearchTools

/-! The agent session, after pi's `packages/coding-agent/src/core/agent-session.ts`, MIT; see
THIRD-PARTY-LICENSES. It owns the model, thinking level, tools, session file, extension processes,
and message queues, and runs prompts through the agent loop with pi's persistence, retry, and
compaction behavior. Every mode (print, JSON, RPC, TUI) drives one. -/
namespace LeanAgent
open Lean

/-- Events for the active mode, beyond the agent loop's own. -/
inductive SessionEvent where
  | agent (event : AgentEvent)
  | compactionStart (reason : String)
  | compactionEnd (reason : String) (result : Option CompactionResult) (error : Option String)
  | autoRetryStart (attempt maxAttempts delayMs : Nat) (error : String)
  | autoRetryEnd (success : Bool) (attempt : Nat) (error : Option String)
  | notify (message kind : String)
  | status (key : String) (text : Option String)
  | queueUpdate (steering followUp : Array String)
  | sessionChanged
  | modelChanged

structure SessionConfig where
  cwd : String
  settings : Settings
  mode : String
  toolNames : List String
  customPrompt : Option String := none
  appendPrompt : List String := []
  contextFiles : Array (String × String) := #[]
  skills : Array Skill := #[]
  templates : Array PromptTemplate := #[]
  env : String → Option String := fun _ => none
  sessionDir : Option String := none
  persist : Bool := true
  /-- CLI request options (`--max-tokens`, `--region`, `--profile`), the base of every request. -/
  streamOptions : StreamOptions := {}
  /-- Which credentials extensions and user shell commands see; the default hides all of them. -/
  credentials : CredentialPolicy := {}

structure AgentSession where
  cfg : SessionConfig
  models : IO.Ref (Array Model)
  auth : IO.Ref Auth
  model : IO.Ref (Option Model)
  thinking : IO.Ref String
  session : IO.Ref SessionManager
  extensions : IO.Ref ExtensionHost
  builtinTools : Array AgentTool
  activeTools : IO.Ref (List String)
  steering : IO.Ref (Array Message)
  followUps : IO.Ref (Array Message)
  /-- `bashExecution` entries of user shell commands (`!cmd`, RPC `bash`) that finished while a run
  was active, held until the run ends (pi's `_pendingBashMessages`). -/
  pendingBash : IO.Ref (Array Json)
  context : IO.Ref AgentContext
  streaming : IO.Ref Bool
  /-- The current run's abort signal. -/
  signal : IO.Ref AbortSignal
  /-- The abort signal of a compaction in progress. It is separate from `signal` because a
  compaction can start in the middle of a run, which keeps polling its own signal. -/
  compactionSignal : IO.Ref (Option AbortSignal)
  listeners : IO.Ref (Array (SessionEvent → IO Unit))
  /-- Called for extension UI requests; returns pi's response shape. -/
  ui : IO.Ref (Json → IO Json)
  overflowRecovery : IO.Ref Bool

def AgentSession.emit (s : AgentSession) (e : SessionEvent) : IO Unit := do
  for l in ← s.listeners.get do
    try l e catch _ => pure ()

def AgentSession.subscribe (s : AgentSession) (l : SessionEvent → IO Unit) : IO Unit := s.listeners.modify (·.push l)

def AgentSession.sessionManager (s : AgentSession) : IO SessionManager := s.session.get

/-! ## Tools and the system prompt -/

def AgentSession.extensionTools (s : AgentSession) : IO (Array (AgentTool × ExtensionTool)) := do
  (← s.extensions.get).agentTools

/-- Active tools: extension tools override built-ins of the same name (pi's precedence). -/
def AgentSession.tools (s : AgentSession) : IO (Array AgentTool) := do
  let active ← s.activeTools.get
  let ext := (← s.extensionTools).map (·.1)
  let builtins := s.builtinTools.filter fun t => active.contains t.name && !ext.any (·.name == t.name)
  return builtins ++ ext.filter fun t => active.contains t.name || !s.builtinTools.any (·.name == t.name)

def AgentSession.systemPromptParts (s : AgentSession) : IO (String × Array (String × String)) := do
  let tools := (← s.tools).toList.map (·.name)
  let ext ← s.extensionTools
  let snippets := ext.toList.filterMap fun (_, t) => t.promptSnippet.map (t.tool.name, ·)
  let guidelines := ext.toList.flatMap (·.2.promptGuidelines)
  return LeanAgent.systemPromptParts s.cfg.cwd tools s.cfg.customPrompt s.cfg.appendPrompt s.cfg.contextFiles
    (skillsPromptSection s.cfg.skills tools) snippets guidelines

/-- System messages that bring the transcript's prompt to the current one: everything for a new
transcript, else the changed and removed sections. -/
def AgentSession.promptUpdate (s : AgentSession) (messages : Array Message) : IO (Option Message) := do
  let (preamble, sections) ← s.systemPromptParts
  let systems := messages.filterMap fun | .system m => some m | _ => none
  if systems.isEmpty then
    return some (.system { content := preamble, sections := sections.map fun (k, v) => (k, some v), timestamp := ← nowMs })
  let current := currentSections messages
  let changed := sections.filter fun (k, v) => (current.find? (·.1 == k)).map (·.2) != some v
  let removed := current.filter fun (k, _) => !sections.any (·.1 == k)
  if changed.isEmpty && removed.isEmpty then return none
  let patched := changed.map (fun (k, v) => (k, some v)) ++ removed.map (fun (k, _) => (k, none))
  return some (.system { sections := patched, timestamp := ← nowMs })

/-! ## Model and thinking -/

def AgentSession.setThinking (s : AgentSession) (level : String) (record := true) : IO Unit := do
  let effective := match ← s.model.get with
    | some m => m.clampThinkingLevel level
    | none => "off"
  if effective != (← s.thinking.get) then
    s.thinking.set effective
    if record then discard <| (← s.session.get).appendThinkingLevel effective

def AgentSession.setModel (s : AgentSession) (m : Model) (record := true) : IO Unit := do
  s.model.set (some m)
  if record then discard <| (← s.session.get).appendModelChange m.provider m.id
  let perModel := (s.cfg.settings.path? ["modelThinkingLevels", s!"{m.provider}/{m.id}"]).bind (·.getStr?.toOption)
  s.setThinking (perModel.getD (← s.thinking.get)) record
  s.emit .modelChanged
  (← s.extensions.get).notify (obj [("type", toJson "model_select"), ("model", obj [("provider", toJson m.provider),
    ("id", toJson m.id)]), ("source", toJson "set")])

/-! ## Session context -/

/-- Reload the agent context from the session's active branch. -/
def AgentSession.reloadContext (s : AgentSession) : IO Unit := do
  let st ← (← s.session.get).get
  s.context.set { messages := st.contextMessages, tools := ← s.tools }

/-- Append the held `bashExecution` entries to the session and reload the context (pi's
`_flushPendingBashMessages`). The queue is taken in one step, so two callers never append an entry
twice. -/
def AgentSession.flushPendingBash (s : AgentSession) : IO Unit := do
  let pending ← s.pendingBash.modifyGet fun q => (q, #[])
  if pending.isEmpty then return
  let mgr ← s.session.get
  for m in pending do discard <| mgr.append "message" [("message", m)]
  s.reloadContext

/-- Record a user shell command's result (pi's `recordBashResult`). With no run active it goes to the
session and the context at once. During a run it is held and appended when the run ends: the run
works on its own copy of the context, which it writes back when it ends, and an entry appended in
the middle of the run would land between the run's messages, possibly between a tool call and its
result. -/
def AgentSession.recordBashResult (s : AgentSession) (command output : String) (exitCode : Nat)
    (excludeFromContext : Bool) : IO Unit := do
  let m := obj [("role", toJson "bashExecution"), ("command", toJson command), ("output", toJson output),
    ("exitCode", toJson exitCode), ("cancelled", toJson false), ("truncated", toJson false),
    ("timestamp", toJson (← nowMs)), ("excludeFromContext", toJson excludeFromContext)]
  s.pendingBash.modify (·.push m)
  -- Checked after the push, so a run that ends meanwhile, and has already flushed, leaves nothing held.
  unless ← s.streaming.get do s.flushPendingBash

def AgentSession.contextUsage (s : AgentSession) : IO (Nat × Nat) := do
  let tokens := compactionContextTokens (← s.context.get).messages
  return (tokens, ((← s.model.get).map (·.contextWindow)).getD 0)

/-! ## Compaction -/

/-- The error of a compaction that the user or an extension cancelled. -/
def compactionCancelled : String := "Compaction cancelled"

/-- pi's error for a prompt sent while a manual compaction is in progress. -/
def promptDuringCompaction : String :=
  "Cannot submit a prompt while compaction is in progress. Wait for compaction to finish and retry."

/-- Whether a compaction is in progress. -/
def AgentSession.compacting (s : AgentSession) : IO Bool := return (← s.compactionSignal.get).isSome

/-- Stop the current run and a compaction in progress, and drop the queued messages. -/
def AgentSession.abort (s : AgentSession) : IO Unit := do
  -- The run and the compaction poll their signals on other threads.
  writeShared (← s.signal.get) true
  if let some compaction ← s.compactionSignal.get then writeShared compaction true
  writeShared s.steering #[]
  writeShared s.followUps #[]

/-- Run a prepared compaction, which `signal` aborts. -/
private def AgentSession.runPlan (s : AgentSession) (mgr : SessionManager) (model : Model) (plan : CompactionPlan)
    (custom : Option String) (reason : String) (signal : AbortSignal) : IO (Option CompactionResult) := do
  s.emit (.compactionStart reason)
  let ext ← s.extensions.get
  let cancelled ← ext.dispatch (obj [("type", toJson "session_before_compact"), ("reason", toJson reason),
      ("customInstructions", toJson custom), ("tokensBefore", toJson plan.tokensBefore)]) false
    fun acc r => if (r.getObjValAs? Bool "cancel").toOption.getD false then (true, true) else (acc, false)
  if cancelled then
    s.emit (.compactionEnd reason none (some compactionCancelled))
    if reason == "manual" then throw <| IO.userError compactionCancelled
    return none
  try
    let apiKey ← (← s.auth.get).apiKey model.provider
    let thinking ← s.thinking.get
    let options : StreamOptions := { s.cfg.streamOptions with
      apiKey, reasoning := if model.reasoning && thinking != "off" then some thinking else none }
    let result ← runCompaction plan (providerStream s.cfg.env) model options custom signal
    discard <| mgr.appendCompaction result
    s.reloadContext
    s.emit (.compactionEnd reason (some result) none)
    ext.notify (obj [("type", toJson "session_compact"), ("reason", toJson reason), ("fromExtension", toJson false)])
    return some result
  catch e =>
    -- An aborted compaction is reported as cancelled.
    let cancelled ← signal.get
    let prefix_ := match reason with
      | "overflow" => "Context overflow recovery failed: " | "threshold" => "Auto-compaction failed: " | _ => "Compaction failed: "
    s.emit (.compactionEnd reason none (some (if cancelled then compactionCancelled else prefix_ ++ toString e)))
    if reason == "manual" then throw (if cancelled then IO.userError compactionCancelled else e)
    return none

/-- Take the compaction slot with a fresh abort signal; `none` when a compaction holds it. One
compaction at a time means that `abort` always reaches the one that is running. -/
def AgentSession.claimCompaction (s : AgentSession) : IO (Option AbortSignal) := do
  let signal ← IO.mkRef false
  let claimed ← s.compactionSignal.modifyGet fun current =>
    if current.isSome then (false, current) else (true, some signal)
  return if claimed then some signal else none

/-- Give the compaction slot back. -/
def AgentSession.releaseCompaction (s : AgentSession) : IO Unit := writeShared s.compactionSignal none

/-! A run and a manual compaction must not overlap: both rewrite the context and the session. Each
side first sets its own mark (`streaming` for a run, the compaction slot for a compaction) and
then reads the other's, and gives way if it is set. In whatever order two threads take these four
steps, at least one side sees the other's mark. -/

/-- A run's first step: mark the session as running. `false` when a run already is. -/
def AgentSession.markRun (s : AgentSession) : IO Bool :=
  return !(← s.streaming.modifyGet fun active => (active, true))

/-- A run's second step, after `markRun`: `false` when a compaction holds the slot, and the mark
is then removed. No run was active before `markRun`, so that compaction is a manual one. -/
def AgentSession.confirmRun (s : AgentSession) : IO Bool := do
  if ← s.compacting then
    writeShared s.streaming false
    return false
  return true

/-- A manual compaction's second step, after `claimCompaction`: `false` when a run is active, and
the slot is then given back. -/
def AgentSession.confirmManualCompaction (s : AgentSession) : IO Bool := do
  if ← s.streaming.get then
    s.releaseCompaction
    return false
  return true

/-- Take the slot for a manual compaction; `none` when a compaction or a run is in progress. -/
private def AgentSession.claimManualCompaction (s : AgentSession) : IO (Option AbortSignal) := do
  let some signal ← s.claimCompaction | return none
  return if ← s.confirmManualCompaction then some signal else none

/-- Start a manual compaction as pi's `compact` does: stop the current run and any other
compaction, wait for them to end, and take the slot. From here until `compact` returns, `prompt`
refuses new prompts. The run is stopped once, here or by the caller (`abort := false`, after
`tryBeginManualCompaction`): a second `abort` would drop the messages that were queued since. -/
partial def AgentSession.beginManualCompaction (s : AgentSession) (abort := true) : IO AbortSignal := do
  if abort then s.abort
  while (← s.streaming.get) || (← s.compacting) do IO.sleep 20
  match ← s.claimManualCompaction with
  | some signal => return signal
  | none => s.beginManualCompaction (abort := false)

/-- `beginManualCompaction` without the wait, for the thread that reads commands: stop the current
run and any other compaction, and take the slot if nothing is running any more. A command that
follows is then handled after the compaction has begun. -/
def AgentSession.tryBeginManualCompaction (s : AgentSession) : IO (Option AbortSignal) := do
  s.abort
  s.claimManualCompaction

/-- Wait for a manual compaction in progress to end. -/
def AgentSession.awaitManualCompaction (s : AgentSession) : IO Unit := do
  while !(← s.streaming.get) && (← s.compacting) do IO.sleep 20

/-- How a new message enters the session. -/
inductive Admission where
  /-- Nothing was running. The session is now marked as running, and the caller starts the run. -/
  | start
  /-- A run is active: the message is queued for it. -/
  | queue
  /-- A manual compaction is in progress, and no run starts during one. -/
  | compacting
  deriving BEq, Repr

/-- Decide how a new message enters the session. The session is marked as running when the answer
is `start`. `prompt` reports `compacting` to its caller as a refusal. An extension's message has
no caller to tell, so with `wait` it waits for the compaction to end. -/
partial def AgentSession.admit (s : AgentSession) (wait := false) : IO Admission := do
  if wait then s.awaitManualCompaction
  if !(← s.markRun) then return .queue
  if ← s.confirmRun then return .start
  if wait then s.admit wait else return .compacting

/-- Compact the session: on request (`manual`), or for the run that needs it (`threshold`,
`overflow`). `abort` (Escape) sets the compaction's signal as well as the run's, as pi's `abort`
cancels both; the run's signal stays in place, since a compaction between two turns must not take
it over. A caller that has run `tryBeginManualCompaction` passes its result as `claimed` and sets
`aborted`: the run is stopped already. An automatic compaction does nothing while another one
runs. -/
def AgentSession.compact (s : AgentSession) (custom : Option String := none) (reason := "manual")
    (claimed : Option AbortSignal := none) (aborted := false) : IO (Option CompactionResult) := do
  let slot ← match claimed with
    | some signal => pure (some signal)
    | none =>
      if reason == "manual" then some <$> s.beginManualCompaction (abort := !aborted) else s.claimCompaction
  let some signal := slot | return none
  try
    let some model ← s.model.get | throw <| IO.userError "No model selected."
    let mgr ← s.session.get
    let st ← mgr.get
    let path := st.branch
    let settings := compactionSettings s.cfg.settings model
    let some plan := prepareCompaction path settings | do
      if reason == "manual" then
        throw <| IO.userError (if path.back?.map (·.type) == some "compaction" then "Already compacted"
          else "Nothing to compact (session too small)")
      return none
    s.runPlan mgr model plan custom reason signal
  finally s.releaseCompaction

/-! ## Retry (pi's `isRetryableAssistantError`) -/

private def lowerHas (s part : String) : Bool := (s.toLower.splitOn part).length > 1

def isRetryableError (m : AssistantMessage) : Bool :=
  m.stopReason == .error && Id.run do
    let e := m.errorMessage.getD ""
    let nonRetryable := ["usagelimiterror", "monthly usage limit reached", "available balance", "insufficient_quota",
      "out of budget", "quota exceeded", "billing"]
    if nonRetryable.any (lowerHas e ·) then return false
    let retryable := ["overloaded", "rate limit", "rate_limit", "ratelimit", "too many requests", " 429", "429 ", " 500", "500 ",
      " 502", "502 ", " 503", "503 ", " 504", "504 ", "529", "service unavailable", "service_unavailable", "server error",
      "server_error", "internal error", "internal_error", "provider returned an error", "network error", "connection error",
      "connection refused", "connection lost", "connection closed", "fetch failed", "econnreset", "econnaborted",
      "econnrefused", "etimedout", "epipe", "socket hang up", "timed out", "timeout", "terminated", "ended without",
      "you can retry your request", "resourceexhausted", "throttling"]
    return retryable.any (lowerHas e ·) || e.startsWith "429" || e.startsWith "500" || e.startsWith "502" ||
      e.startsWith "503" || e.startsWith "504"

/-! ## Running the agent -/

private def contentJson (content : Array Content) : Json := toJson content

private def messageOfJson (j : Json) : Option Message := Message.ofJson? j

/-- Extension hooks for one loop run. -/
private def loopHooks (s : AgentSession) (ext : ExtensionHost) : IO (LoopConfig → LoopConfig) := do
  let hasToolCall ← ext.subscribed "tool_call"
  let hasToolResult ← ext.subscribed "tool_result"
  let hasContext ← ext.subscribed "context"
  return fun c => { c with
    beforeToolCall := if !hasToolCall then none else some fun ctx _ => do
      let event := obj [("type", toJson "tool_call"), ("toolName", toJson ctx.toolCall.name),
        ("toolCallId", toJson ctx.toolCall.id), ("input", ctx.args)]
      ext.dispatch event (none : Option BeforeToolCallResult) fun acc r =>
        let block := (r.getObjValAs? Bool "block").toOption.getD false
        let args := field? r "input"
        let reason := (r.getObjValAs? String "reason").toOption
        let terminate := (r.getObjValAs? Bool "terminate").toOption.getD false
        let next : BeforeToolCallResult := { block, reason, terminate, args := args <|> (acc.bind (·.args)) }
        (some next, block)
    afterToolCall := if !hasToolResult then none else some fun ctx _ => do
      let event := obj [("type", toJson "tool_result"), ("toolName", toJson ctx.toolCall.name),
        ("toolCallId", toJson ctx.toolCall.id), ("input", ctx.args), ("content", contentJson ctx.result.content),
        ("details", ctx.result.details), ("isError", toJson ctx.isError)]
      ext.dispatch event (none : Option AfterToolCallResult) fun acc r =>
        let content := (r.getObjValAs? (Array Json) "content").toOption.map (·.filterMap Content.ofJson?)
        let details := field? r "details" <|> acc.bind (·.details)
        let isError := (r.getObjValAs? Bool "isError").toOption <|> acc.bind (·.isError)
        let patch : AfterToolCallResult := { content := content <|> acc.bind (·.content), details, isError }
        (some patch, false)
    transformContext := if !hasContext then none else some fun messages _ => do
      let event := obj [("type", toJson "context"), ("messages", toJson (messages.filter (·.role != "system")))]
      let replaced ← ext.dispatch event (none : Option (Array Message)) fun acc r =>
        match (r.getObjValAs? (Array Json) "messages").toOption with
        | some ms => (some (ms.filterMap messageOfJson), false)
        | none => (acc, false)
      return match replaced with
        | some ms => (match currentSystemMessage messages with | some sys => #[Message.system sys] | none => #[]) ++ ms
        | none => messages }

/-- Pop queued messages: all, or one at a time (pi's default). -/
private def popQueue (q : IO.Ref (Array Message)) (all : Bool) : IO (Array Message) :=
  q.modifyGet fun xs => if all then (xs, #[]) else (xs.extract 0 1, xs.extract 1 xs.size)

def AgentSession.queueTexts (s : AgentSession) : IO (Array String × Array String) := do
  let text (m : Message) := match m with | .user c _ => contentText c | _ => ""
  return ((← s.steering.get).map text, (← s.followUps.get).map text)

private def emitQueue (s : AgentSession) : IO Unit := do
  let (a, b) ← s.queueTexts
  s.emit (.queueUpdate a b)

/-- One low-level run (new prompt messages, or a continuation) with persistence and hooks. -/
partial def AgentSession.runLoop (s : AgentSession) (prompts : Option (Array Message)) : IO Unit := do
  let some model ← s.model.get | throw <| IO.userError "No model selected. Use --model or /model to choose one."
  let mgr ← s.session.get
  let ext ← s.extensions.get
  -- The signal `run` installed: one abort stops the prompt, its retries, and its compactions.
  let signal ← s.signal.get
  let thinking ← s.thinking.get
  let st ← mgr.get
  let base : LoopConfig := {
    model
    options := { s.cfg.streamOptions with
      reasoning := if thinking == "off" then none else some thinking, sessionId := some st.id
      maxTokens := s.cfg.streamOptions.maxTokens <|> (s.cfg.settings.path? ["maxTokens"]).bind (·.getNat?.toOption) }
    getApiKey := some fun provider => do (← s.auth.get).apiKey provider
    getSteeringMessages := do
      let m ← popQueue s.steering (s.cfg.settings.string? "steeringMode" == some "all")
      unless m.isEmpty do emitQueue s
      return m
    getFollowUpMessages := do
      let m ← popQueue s.followUps (s.cfg.settings.string? "followUpMode" == some "all")
      unless m.isEmpty do emitQueue s
      return m
    prepareNextTurn := some fun _ => do
      -- An aborted run ends at its next request; it starts no compaction on the way.
      if ← signal.get then return none
      -- Compact between turns when the context nears the window (pi's threshold check).
      let msgs := (← s.context.get).messages
      let settings := compactionSettings s.cfg.settings model
      if shouldCompact (compactionContextTokens msgs) model.contextWindow settings then
        if (← s.compact none "threshold").isSome then
          return some { context := some (← s.context.get) }
      return none }
  let config := (← loopHooks s ext) base
  let toJsonEvent (e : AgentEvent) : Json := toJson e
  let emit : EventSink := fun e => do
    match e with
    | .messageEnd m =>
      discard <| mgr.appendMessage m
      -- Keep the session's context current for the footer and between-turn checks.
      s.context.modify fun c => { c with messages := c.messages.push m }
      if let .assistant a := m then
        if a.stopReason != .error && a.stopReason != .length then s.overflowRecovery.set false
    | _ => pure ()
    if ← ext.subscribed e.type then ext.notify (toJsonEvent e)
    s.emit (.agent e)
  s.context.modify fun c => { c with tools := c.tools }
  let ctx := { (← s.context.get) with tools := ← s.tools }
  let result ← match prompts with
    | some ps => runAgentLoop ps ctx config emit signal (providerStream s.cfg.env)
    | none => runAgentLoopContinue ctx config emit signal (providerStream s.cfg.env)
  s.context.set result.context

/-- After a run: retry retryable errors with backoff, recover from context overflow by compacting,
and compact at the threshold (pi's `_handlePostAgentRun` and `_checkCompaction`). -/
partial def AgentSession.afterRun (s : AgentSession) (attempt : Nat) : IO Unit := do
  let some (.assistant last) := (← s.context.get).messages.back? | return
  let some model ← s.model.get | return
  if ← (← s.signal.get).get then return
  let retry := (s.cfg.settings.get? "retry").getD (obj [])
  let enabled := (retry.getObjValAs? Bool "enabled").toOption.getD true
  let maxRetries := (retry.getObjValAs? Nat "maxRetries").toOption.getD 3
  let baseDelay := (retry.getObjValAs? Nat "baseDelayMs").toOption.getD 2000
  let dropLast := s.context.modify fun c => { c with messages := c.messages.pop }
  if isContextOverflow last model.contextWindow then
    if ← s.overflowRecovery.get then
      s.emit (.compactionEnd "overflow" none (some "Context overflow recovery failed after one compact-and-retry attempt. Try reducing context or switching to a larger-context model."))
      return
    s.overflowRecovery.set true
    let mgr ← s.session.get
    if let some leaf := (← mgr.get).leaf then
      discard <| mgr.append "context_edit" [("targetId", toJson leaf), ("replacement", .null)]
    if (← s.compact none "overflow").isSome then
      s.runLoop none
      s.afterRun 0
    return
  if enabled && isRetryableError last && attempt < maxRetries then
    let delay := min (baseDelay * 2 ^ attempt) 60000
    s.emit (.autoRetryStart (attempt + 1) maxRetries delay (last.errorMessage.getD ""))
    let signal ← s.signal.get
    let deadline := (← IO.monoMsNow) + delay
    while (← IO.monoMsNow) < deadline do
      if ← signal.get then
        s.emit (.autoRetryEnd false (attempt + 1) (some "Retry cancelled"))
        return
      IO.sleep 50
    dropLast
    s.runLoop none
    let ok := match (← s.context.get).messages.back? with
      | some (.assistant a) => a.stopReason != .error
      | _ => true
    s.emit (.autoRetryEnd ok (attempt + 1) (if ok then none else some "retry failed"))
    unless ok do s.afterRun (attempt + 1)
    return
  let settings := compactionSettings s.cfg.settings model
  if last.stopReason != .error && shouldCompact last.usage.contextTokens model.contextWindow settings then
    discard <| s.compact none "threshold"

/-- Run new prompt messages to completion, including retries and compaction. The caller has been
admitted (`admit` answered `start`), which marked the session as running; the mark ends here.
`onStarted` runs when the run is about to send its first request (pi's `onStarted`). -/
def AgentSession.run (s : AgentSession) (messages : Array Message) (onStarted : IO Unit := pure ()) : IO Unit := do
  try
    -- One abort signal for the whole run. An abort during the compaction below also stops the
    -- prompt: as in pi, a run aborted before it starts ends at its first request.
    writeShared s.signal (← IO.mkRef false)
    -- Compact before the run when the previous response already filled the window.
    if let some model ← s.model.get then
      if let some (.assistant a) := (← s.context.get).messages.back? then
        if shouldCompact a.usage.contextTokens model.contextWindow (compactionSettings s.cfg.settings model) then
          discard <| s.compact none "threshold"
    let ext ← s.extensions.get
    let promptText := String.join (messages.toList.map fun | .user c _ => contentText c | _ => "")
    let extra ← ext.dispatch (obj [("type", toJson "before_agent_start"), ("prompt", toJson promptText),
        ("systemPrompt", toJson (← s.systemPromptParts).1)]) (#[] : Array Message) fun acc r =>
      match field? r "message" with
      | some m => (acc.push (.user ((match field? m "content" with
          | some (.str t) => #[Content.text t]
          | some (.arr xs) => xs.filterMap Content.ofJson?
          | _ => #[]))), false)
      | none => (acc, false)
    -- Commands held while the run was starting go before its prompt, as they would have while
    -- idle. The loop has not taken its copy of the context yet, so they reach this run.
    s.flushPendingBash
    let update ← s.promptUpdate (← s.context.get).messages
    onStarted
    s.runLoop (some (update.toArray ++ messages ++ extra))
    s.afterRun 0
  finally
    writeShared s.streaming false
    -- Commands that finished during the run go after its messages, for the next turn.
    s.flushPendingBash

/-- pi's prompt handling: extension commands run directly; `input` hooks may transform or handle
the text; skills and templates expand; a running agent queues the message. `onDisposition` is
told what became of the prompt, once, when that is decided (pi's `preflightResult`): `handled` by
an extension, `queued` for the active run, or `started` as a new run. -/
def AgentSession.prompt (s : AgentSession) (text : String) (images : Array Content := #[]) (source := "interactive")
    (behavior : Option String := none) (onDisposition : String → IO Unit := fun _ => pure ()) : IO Unit := do
  let ext ← s.extensions.get
  if text.startsWith "/" then
    let body := (text.drop 1).toString
    let name := String.ofList (body.toList.takeWhile (· != ' '))
    let args := String.ofList ((body.toList.drop name.length).drop 1)
    if ← ext.runCommand name args then
      onDisposition "handled"
      return
  -- As in pi, a manual compaction takes no prompt, and the caller reports the refusal. An
  -- extension's message has no caller to tell, so it waits and is delivered afterwards. An
  -- automatic compaction runs inside a run, where the message is queued below.
  let waits := source == "extension"
  if !(← s.streaming.get) && (← s.compacting) then
    if waits then s.awaitManualCompaction else throw <| IO.userError promptDuringCompaction
  let (text, handled) ← ext.dispatch (obj [("type", toJson "input"), ("text", toJson text), ("source", toJson source)])
    (text, false) fun (t, _) r =>
      match str r "action" with
      | "transform" => ((str r "text" t, false), false)
      | "handled" => ((t, true), true)
      | _ => ((t, false), false)
  if handled then
    onDisposition "handled"
    return
  let text ← expandSkill s.cfg.skills text
  let text := expandPromptTemplate s.cfg.templates text
  let message := Message.user (#[Content.text text] ++ images) (← nowMs)
  match ← s.admit (wait := waits) with
  | .start => s.run #[message] (onDisposition "started")
  | .queue =>
    if behavior == some "followUp" then s.followUps.modify (·.push message) else s.steering.modify (·.push message)
    emitQueue s
    onDisposition "queued"
  | .compacting => throw <| IO.userError promptDuringCompaction

private def AgentSession.startQueued (s : AgentSession) : IO Unit := do
  if (← s.steering.get).isEmpty && (← s.followUps.get).isEmpty then return
  -- `queue`: a run is active and takes them. `compacting`: the next manual compaction delivers them.
  unless (← s.admit) == .start do return
  let messages := (← s.steering.modifyGet fun q => (q, #[])) ++ (← s.followUps.modifyGet fun q => (q, #[]))
  emitQueue s
  if messages.isEmpty then
    writeShared s.streaming false
    s.flushPendingBash
  else discard <| IO.asTask (prio := .dedicated) do
    try s.run messages catch e => s.emit (.notify (toString e) "error")

/-- Start a run for the messages that are queued while no run is active. A message that arrives
while a run is being stopped for a manual compaction is queued for a run that no longer takes it,
so `/compact` and RPC `compact` call this when the compaction ends. It does not throw. -/
def AgentSession.deliverQueued (s : AgentSession) : IO Unit := do
  try s.startQueued catch e => s.emit (.notify (toString e) "error")

/-! ## Sessions -/

private def restoreSelection (s : AgentSession) : IO Unit := do
  let st ← (← s.session.get).get
  let (model?, thinking?) := st.selection
  if let some (provider, id) := model? then
    if let some m := (← s.models.get).find? fun m => m.provider == provider && m.id == id then
      if ← (← s.auth.get).configured provider then s.model.set (some m)
  if let some t := thinking? then
    s.thinking.set (match ← s.model.get with | some m => m.clampThinkingLevel t | none => "off")

def AgentSession.replaceSession (s : AgentSession) (mgr : SessionManager) (restore : Bool) : IO Unit := do
  (← s.extensions.get).notify (obj [("type", toJson "session_shutdown"), ("reason", toJson "new")])
  s.session.set mgr
  if restore then restoreSelection s
  else
    if let some m ← s.model.get then discard <| mgr.appendModelChange m.provider m.id
    discard <| mgr.appendThinkingLevel (← s.thinking.get)
  s.reloadContext
  (← s.extensions.get).notify (obj [("type", toJson "session_start"), ("reason", toJson (if restore then "resume" else "new"))])
  s.emit .sessionChanged

def AgentSession.newSession (s : AgentSession) : IO Unit := do
  let current ← (← s.session.get).get
  s.replaceSession (← SessionManager.create s.cfg.cwd (some current.sessionDir) s.cfg.persist) false

def AgentSession.switchSession (s : AgentSession) (path : String) : IO Unit := do
  let mgr ← SessionManager.open path
  -- `--no-session` holds for the whole process: a session opened later is not written to either.
  unless s.cfg.persist do mgr.modify fun st => { st with persist := false }
  s.replaceSession mgr true

/-- Fork before a user message (its text returns for editing) or clone at an entry. -/
def AgentSession.fork (s : AgentSession) (entryId : String) (before : Bool) : IO (Option String) := do
  let mgr ← s.session.get
  let st ← mgr.get
  let some entry := st.entries.find? (·.id == entryId) | throw <| IO.userError "Invalid entry ID for forking"
  let (leaf, text) := if before then
      (entry.parentId, (entry.message?.map fun m => String.join (((m.getObjValAs? (Array Json) "content").toOption.getD #[]).filterMap
        fun c => (c.getObjValAs? String "text").toOption).toList))
    else (some entryId, none)
  s.replaceSession (← mgr.branchedFrom leaf) true
  return text

/-- Move the leaf to an entry (pi's `/tree` without a branch summary). -/
def AgentSession.navigate (s : AgentSession) (entryId : Option String) : IO Unit := do
  (← s.session.get).modify fun st => { st with leaf := entryId }
  s.reloadContext

/-- Handle an extension action (`send_message`, `set_model`, ...). -/
def AgentSession.handleAction (s : AgentSession) (a : ExtensionAction) : IO Unit := do
  let j := a.json
  match str j "type" with
  | "send_message" =>
    let m := (field? j "message").getD (obj [])
    let content := match field? m "content" with
      | some (.str t) => #[Content.text t]
      | some (.arr xs) => xs.filterMap Content.ofJson?
      | _ => #[]
    let opts := (field? j "options").getD (obj [])
    let message := Message.user content (← nowMs)
    let queue : IO Unit :=
      if str opts "deliverAs" == "followUp" then s.followUps.modify (·.push message) else s.steering.modify (·.push message)
    if ← s.streaming.get then queue
    else if (opts.getObjValAs? Bool "triggerTurn").toOption.getD false then
      discard <| IO.asTask do
        -- The turn waits for a manual compaction to end (see `prompt`).
        match ← s.admit (wait := true) with
        | .start => s.run #[message]
        | _ => queue
    else
      discard <| (← s.session.get).appendCustomMessage (str m "customType" "extension") content
        ((m.getObjValAs? Bool "display").toOption.getD true)
      s.reloadContext
  | "send_user_message" =>
    let text := match field? j "content" with
      | some (.str t) => t
      | some (.arr xs) => "\n".intercalate (xs.toList.filterMap fun c => (c.getObjValAs? String "text").toOption)
      | _ => ""
    let behavior := ((field? j "options").bind (·.getObjValAs? String "deliverAs" |>.toOption))
    discard <| IO.asTask (s.prompt text (source := "extension") (behavior := behavior))
  | "append_entry" => discard <| (← s.session.get).appendCustom (str j "customType") ((field? j "data").getD .null)
  | "set_session_name" => discard <| (← s.session.get).appendSessionInfo (str j "name")
  | "set_active_tools" =>
    s.activeTools.set ((j.getObjValAs? (List String) "toolNames").toOption.getD [])
  | "set_model" =>
    -- Asynchronous: `setModel` notifies extensions, and this runs on the sender's reader thread.
    if let some m := (← s.models.get).find? fun m => m.provider == str j "provider" && m.id == str j "modelId" then
      discard <| IO.asTask (s.setModel m)
  | "set_thinking_level" => s.setThinking (str j "level")
  | "notify" => s.emit (.notify (str j "message") (str j "notifyType" "info"))
  | "set_status" => s.emit (.status (str j "key") (j.getObjValAs? String "text").toOption)
  | "abort" => s.abort
  | other => s.emit (.notify s!"Unknown extension action \"{other}\" from {a.extension}" "warning")

def AgentSession.shutdown (s : AgentSession) : IO Unit := do
  let ext ← s.extensions.get
  ext.notify (obj [("type", toJson "session_shutdown"), ("reason", toJson "quit")])
  ext.shutdown

end LeanAgent
