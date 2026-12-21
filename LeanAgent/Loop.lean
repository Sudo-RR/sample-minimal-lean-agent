-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Transcript
import LeanAgent.Validate
import Std.Sync.Mutex

/-! The agent loop, ported from pi (`packages/agent/src/agent-loop.ts`), MIT; see
THIRD-PARTY-LICENSES. It works with transcript messages throughout and converts them for the model
only at the provider boundary. -/
namespace LeanAgent
open Lean

/-! ## Configuration -/

/-- Context snapshot passed into the loop. -/
structure AgentContext where
  messages : Array Message := #[]
  tools : Array AgentTool := #[]

structure TurnContext where
  message : AssistantMessage
  toolResults : Array ToolResultMessage
  context : AgentContext
  /-- What this loop invocation returns if it exits now. -/
  newMessages : Array Message

inductive TurnDecision where
  | continue | stop
  deriving BEq, Inhabited

/-- Replacement state before another provider request (pi's `AgentLoopTurnUpdate`). -/
structure TurnUpdate where
  context : Option AgentContext := none
  messages : Array Message := #[]
  model : Option Model := none
  thinkingLevel : Option String := none

structure RequestContext where
  context : AgentContext
  model : Model
  thinkingLevel : String

structure RequestUpdate where
  context : Option AgentContext := none
  model : Option Model := none
  thinkingLevel : Option String := none

structure BeforeToolCallContext where
  assistantMessage : AssistantMessage
  toolCall : ToolCallInfo
  args : Json
  context : AgentContext

structure BeforeToolCallResult where
  block : Bool := false
  reason : Option String := none
  terminate : Bool := false
  /-- Replacement arguments (pi's extensions mutate the input object in place). -/
  args : Option Json := none

structure AfterToolCallContext where
  assistantMessage : AssistantMessage
  toolCall : ToolCallInfo
  args : Json
  result : ToolResult
  isError : Bool
  context : AgentContext

/-- Field-by-field overrides; omitted fields keep the executed result's values. -/
structure AfterToolCallResult where
  content : Option (Array Content) := none
  details : Option Json := none
  isError : Option Bool := none
  terminate : Option Bool := none

structure LoopConfig where
  model : Model
  options : StreamOptions := {}
  /-- Must not throw; filter messages the model cannot take. -/
  convertToLlm : Array Message → IO (Array Message) := pure
  transformContext : Option (Array Message → AbortSignal → IO (Array Message)) := none
  /-- Resolves an API key for each call, for short-lived tokens. -/
  getApiKey : Option (String → IO (Option String)) := none
  finishTurn : Option (TurnContext → AbortSignal → IO (Option TurnDecision)) := none
  prepareRequest : Option (RequestContext → AbortSignal → IO (Option RequestUpdate)) := none
  prepareNextTurn : Option (TurnContext → IO (Option TurnUpdate)) := none
  getSteeringMessages : IO (Array Message) := pure #[]
  getFollowUpMessages : IO (Array Message) := pure #[]
  toolExecution : ToolExecutionMode := .parallel
  beforeToolCall : Option (BeforeToolCallContext → AbortSignal → IO (Option BeforeToolCallResult)) := none
  afterToolCall : Option (AfterToolCallContext → AbortSignal → IO (Option AfterToolCallResult)) := none

abbrev EventSink := AgentEvent → IO Unit

/-- Apply a model/thinking replacement; `off` clears the requested level. -/
def LoopConfig.update (c : LoopConfig) (model : Option Model) (level : Option String) : LoopConfig :=
  { c with model := model.getD c.model
           options := { c.options with reasoning := match level with
             | none => c.options.reasoning
             | some "off" => none
             | some l => some l } }

/-! ## Tool declarations -/

private def withToolChanges (m : SystemMessage) (c : ToolStateChanges) : SystemMessage :=
  { m with toolsAdded := c.added, toolsRemoved := c.removed }

/-- Declare tool loadout changes to the model. `context.tools` is what the runtime can
execute; the transcript's system messages declare what the model may call. The difference
goes on the last pending system message, or a new one before the first non-system pending
message, so replay always yields exactly `context.tools`. -/
def declareToolChanges (context : AgentContext) (pending : Array Message) (now : Nat) : Array Message :=
  let executable := context.tools.map (·.tool)
  let systemIndex := (pending.zipIdx.toList.reverse.find? fun (m, _) => m.role == "system").map (·.2)
  match systemIndex with
  | some i =>
    match pending[i]! with
    | .system sys =>
      let baseline := pending.set! i (.system (withToolChanges sys {}))
      let changes := toolStateChanges (currentTools (context.messages ++ baseline)) executable
      if changes.isEmpty && sys.toolsAdded.isEmpty && sys.toolsRemoved.isEmpty then pending
      else baseline.set! i (.system (withToolChanges sys changes))
    | _ => pending
  | none =>
    let changes := toolStateChanges (currentTools (context.messages ++ pending)) executable
    if changes.isEmpty then pending
    else
      let update := Message.system (withToolChanges { content := "", timestamp := now } changes)
      let index := (pending.findIdx? (·.role != "system")).getD pending.size
      pending.extract 0 index ++ #[update] ++ pending.extract index pending.size

/-! ## Streaming one assistant response -/

private def setLast (ctx : IO.Ref AgentContext) (m : Message) : IO Unit :=
  ctx.modify fun c => { c with messages := c.messages.set! (c.messages.size - 1) m }

private def pushMessage (ctx : IO.Ref AgentContext) (m : Message) : IO Unit :=
  ctx.modify fun c => { c with messages := c.messages.push m }

/-- Stream an assistant response. The partial message enters the context on `start` and is
replaced as it grows; the final message replaces it. -/
def streamAssistantResponse (ctx : IO.Ref AgentContext) (config : LoopConfig) (signal : AbortSignal)
    (emit : EventSink) (streamFn : StreamFn) : IO AssistantMessage := do
  let mut messages := (← ctx.get).messages
  if let some transform := config.transformContext then
    messages ← transform messages signal
  let llmMessages ← config.convertToLlm messages
  let resolvedKey ← match config.getApiKey with
    | some f => f config.model.provider
    | none => pure none
  let options := { config.options with apiKey := resolvedKey <|> config.options.apiKey }
  let added ← IO.mkRef false
  let onEvent (event : StreamEvent) : IO Unit := do
    match event.type with
    | "start" =>
      pushMessage ctx (.assistant event.snapshot)
      added.set true
      emit (.messageStart (.assistant event.snapshot))
    | "done" | "error" => pure ()
    | _ =>
      if ← added.get then
        setLast ctx (.assistant event.snapshot)
        emit (.messageUpdate (.assistant event.snapshot) event)
  let started ← nowMs
  -- The stream contract forbids throwing; enforce it so a provider bug ends the run cleanly.
  let final ← try streamFn config.model llmMessages options signal onEvent catch e => do
    let aborted ← signal.get
    pure { model := config.model.id, provider := config.model.provider, api := config.model.api,
           stopReason := if aborted then .aborted else .error, errorMessage := some (toString e),
           timestamp := started }
  let final := { final with thinkingLevel := some (config.options.reasoning.getD "off") }
  if ← added.get then setLast ctx (.assistant final)
  else
    pushMessage ctx (.assistant final)
    emit (.messageStart (.assistant final))
  emit (.messageEnd (.assistant final))
  return final

/-! ## Tool execution -/

def errorToolResult (message : String) : ToolResult := { content := #[.text message] }

private inductive Preparation where
  | immediate (result : ToolResult) (isError : Bool)
  | prepared (tool : AgentTool) (args : Json)

/-- Final outcome of a tool call after hooks ran. -/
structure FinalizedToolCall where
  call : ToolCallInfo
  result : ToolResult
  isError : Bool
  /-- Monotonic milliseconds `execute` took; `none` when the tool did not run. -/
  durationMs : Option Nat := none
  deriving Inhabited

structure ToolBatch where
  messages : Array ToolResultMessage
  terminate : Bool

/-- Early termination needs every finalized result in a nonempty batch to request it. -/
def shouldTerminateToolBatch (calls : Array FinalizedToolCall) : Bool :=
  !calls.isEmpty && calls.all (·.result.terminate)

private def prepareToolCall (context : AgentContext) (assistant : AssistantMessage) (call : ToolCallInfo)
    (config : LoopConfig) (signal : AbortSignal) : IO Preparation := do
  -- Once aborted, skip preparation and hooks; callers still record a result for the call.
  if ← signal.get then return .immediate (errorToolResult "Operation aborted") true
  let some tool := context.tools.find? (·.name == call.name)
    | return .immediate (errorToolResult s!"Tool {call.name} not found") true
  try
    let raw := match tool.prepareArguments with
      | some f => f call.arguments
      | none => call.arguments
    let args ← IO.ofExcept <| (validateToolArguments tool.tool call.name raw call.argumentsError).mapError IO.userError
    if let some before := config.beforeToolCall then
      let decision ← before { assistantMessage := assistant, toolCall := call, args, context } signal
      if ← signal.get then return .immediate (errorToolResult "Operation aborted") true
      if let some d := decision then
        if d.block then
          return .immediate { errorToolResult (d.reason.getD "Tool execution was blocked") with terminate := d.terminate } true
        if let some a := d.args then return .prepared tool a
    return .prepared tool args
  catch e => return .immediate (errorToolResult (toString e)) true

private def updateSink (call : ToolCallInfo) (emit : EventSink) (partialResult : ToolResult) : IO Unit :=
  emit (.toolExecutionUpdate call.id call.name call.arguments partialResult)

private def executePrepared (call : ToolCallInfo) (tool : AgentTool) (args : Json) (signal : AbortSignal)
    (onUpdate : ToolResult → IO Unit) : IO (ToolResult × Bool × Nat) := do
  let accepting ← IO.mkRef true
  let start ← IO.monoMsNow
  try
    let result ← tool.execute call.id args signal fun p => do if ← accepting.get then onUpdate p
    accepting.set false
    return (result, result.isError, (← IO.monoMsNow) - start)
  catch e =>
    accepting.set false
    return (errorToolResult (toString e), true, (← IO.monoMsNow) - start)

private def finalizeExecuted (context : AgentContext) (assistant : AssistantMessage) (call : ToolCallInfo)
    (args : Json) (executed : ToolResult × Bool × Nat) (config : LoopConfig) (signal : AbortSignal) :
    IO FinalizedToolCall := do
  let (executedResult, executedError, durationMs) := executed
  let mut result := executedResult
  let mut isError := executedError
  if let some after := config.afterToolCall then
    try
      if let some o ← after { assistantMessage := assistant, toolCall := call, args, result, isError, context } signal then
        result := { result with content := o.content.getD result.content, details := o.details.getD result.details,
                                terminate := o.terminate.getD result.terminate }
        isError := o.isError.getD isError
    catch e =>
      result := errorToolResult (toString e)
      isError := true
  return { call, result, isError, durationMs := some durationMs }

private def emitToolExecutionEnd (f : FinalizedToolCall) (emit : EventSink) : IO Unit :=
  emit (.toolExecutionEnd f.call.id f.call.name f.result f.isError f.durationMs)

private def toolResultMessage (f : FinalizedToolCall) : IO ToolResultMessage := do
  return { toolCallId := f.call.id, toolName := f.call.name, content := f.result.content,
           details := f.result.details, isError := f.isError, durationMs := f.durationMs,
           timestamp := ← nowMs }

private def emitToolResultMessage (m : ToolResultMessage) (emit : EventSink) : IO Unit := do
  emit (.messageStart (.toolResult m))
  emit (.messageEnd (.toolResult m))

/-- A `length` stop may have truncated every tool call's arguments; fail them all. -/
def failToolCallsFromTruncatedMessage (calls : Array ToolCallInfo) (emit : EventSink) : IO ToolBatch := do
  let mut messages := #[]
  for call in calls do
    emit (.toolExecutionStart call.id call.name call.arguments)
    let text := s!"Tool call \"{call.name}\" was not executed: the response hit the output token limit, so its arguments may be truncated. Re-issue the tool call with complete arguments."
    let f : FinalizedToolCall := { call, isError := true, result := errorToolResult text }
    emitToolExecutionEnd f emit
    let m ← toolResultMessage f
    emitToolResultMessage m emit
    messages := messages.push m
  return { messages, terminate := false }

private def executeSequential (context : AgentContext) (assistant : AssistantMessage) (calls : Array ToolCallInfo)
    (config : LoopConfig) (signal : AbortSignal) (emit : EventSink) : IO ToolBatch := do
  let mut finalized := #[]
  let mut messages := #[]
  for call in calls do
    emit (.toolExecutionStart call.id call.name call.arguments)
    let f ← match ← prepareToolCall context assistant call config signal with
      | .immediate result isError => pure { call, result, isError }
      | .prepared tool args => do
        let executed ← executePrepared call tool args signal (updateSink call emit)
        finalizeExecuted context assistant call args executed config signal
    emitToolExecutionEnd f emit
    let m ← toolResultMessage f
    emitToolResultMessage m emit
    finalized := finalized.push f
    messages := messages.push m
  return { messages, terminate := shouldTerminateToolBatch finalized }

/-- Prepare every call in order, then run the allowed ones concurrently. `tool_execution_end`
follows completion order; result messages follow the assistant's call order. -/
private def executeParallel (context : AgentContext) (assistant : AssistantMessage) (calls : Array ToolCallInfo)
    (config : LoopConfig) (signal : AbortSignal) (emit : EventSink) : IO ToolBatch := do
  let lock ← Std.Mutex.new ()
  let emitLocked : EventSink := fun e => lock.atomically (emit e)
  let mut entries : Array (FinalizedToolCall ⊕ IO FinalizedToolCall) := #[]
  for call in calls do
    emit (.toolExecutionStart call.id call.name call.arguments)
    match ← prepareToolCall context assistant call config signal with
    | .immediate result isError =>
      let f : FinalizedToolCall := { call, result, isError }
      emitToolExecutionEnd f emit
      entries := entries.push (.inl f)
    | .prepared tool args =>
      entries := entries.push <| .inr do
        if ← signal.get then
          let f : FinalizedToolCall := { call, result := errorToolResult "Operation aborted", isError := true }
          emitToolExecutionEnd f emitLocked
          return f
        let executed ← executePrepared call tool args signal (updateSink call emitLocked)
        let f ← finalizeExecuted context assistant call args executed config signal
        emitToolExecutionEnd f emitLocked
        return f
  let running : Array (FinalizedToolCall ⊕ Task (Except IO.Error FinalizedToolCall)) ← entries.mapM fun
    | .inl f => pure (Sum.inl f)
    | .inr job => Sum.inr <$> IO.asTask job .dedicated
  let ordered ← (running.zip calls).mapM fun
    | (.inl f, _) => pure f
    | (.inr task, call) => do
      match ← IO.wait task with
      | .ok f => pure f
      | .error e => pure { call, result := errorToolResult (toString e), isError := true }
  let mut messages := #[]
  for f in ordered do
    let m ← toolResultMessage f
    emitToolResultMessage m emit
    messages := messages.push m
  return { messages, terminate := shouldTerminateToolBatch ordered }

/-- Sequential when configured, or when any called tool requires it; parallel otherwise. -/
def executeToolCalls (context : AgentContext) (assistant : AssistantMessage) (config : LoopConfig)
    (signal : AbortSignal) (emit : EventSink) : IO ToolBatch :=
  let calls := assistant.toolCallInfos
  let anySequential := calls.any fun c =>
    (context.tools.find? (·.name == c.name)).bind (·.executionMode) == some .sequential
  if config.toolExecution == .sequential || anySequential then executeSequential context assistant calls config signal emit
  else executeParallel context assistant calls config signal emit

/-! ## The loop -/

/-- Main loop shared by `runAgentLoop` and `runAgentLoopContinue`. The inner loop runs while
tool calls or steering messages remain; the outer loop resumes for follow-up messages. -/
def runLoop (ctx : IO.Ref AgentContext) (newMessages : IO.Ref (Array Message)) (initialConfig : LoopConfig)
    (signal : AbortSignal) (emit : EventSink) (streamFn : StreamFn) : IO Unit := do
  let mut config := initialConfig
  let mut lastTurn : Option TurnContext := none
  let mut explicitContinuation := false
  -- Steering queued before the run starts (the user typed while waiting).
  let mut pending ← config.getSteeringMessages
  repeat
    let mut hasMoreToolCalls := true
    while hasMoreToolCalls || !pending.isEmpty do
      let mut prepared : Array Message := #[]
      if let some turn := lastTurn then
        if let some prepareNext := config.prepareNextTurn then
          if let some update ← prepareNext turn then
            if let some c := update.context then ctx.set c
            prepared := update.messages
            config := config.update update.model update.thinkingLevel
        -- Preparation can be long; pick up steering queued meanwhile, but poll at most once
        -- per turn so one-at-a-time queues deliver one message.
        if pending.isEmpty then pending ← config.getSteeringMessages
        emit .turnStart
      for m in declareToolChanges (← ctx.get) (prepared ++ pending) (← nowMs) do
        emit (.messageStart m)
        emit (.messageEnd m)
        pushMessage ctx m
        newMessages.modify (·.push m)
      pending := #[]
      if let some prepare := config.prepareRequest then
        let request : RequestContext :=
          { context := ← ctx.get, model := config.model, thinkingLevel := config.options.reasoning.getD "off" }
        if let some update ← prepare request signal then
          if let some c := update.context then ctx.set c
          config := config.update update.model update.thinkingLevel
      let message ← streamAssistantResponse ctx config signal emit streamFn
      newMessages.modify (·.push (.assistant message))
      if message.stopReason == .error || message.stopReason == .aborted then
        let turn := { message, toolResults := #[], context := ← ctx.get, newMessages := ← newMessages.get }
        if let some finish := config.finishTurn then discard <| finish turn signal
        emit (.turnEnd (.assistant message) #[])
        emit (.agentEnd (← newMessages.get))
        return
      let calls := message.toolCallInfos
      let mut toolResults := #[]
      hasMoreToolCalls := false
      unless calls.isEmpty do
        let batch ← if message.stopReason == .length then failToolCallsFromTruncatedMessage calls emit
          else executeToolCalls (← ctx.get) message config signal emit
        toolResults := batch.messages
        hasMoreToolCalls := !batch.terminate
        for r in toolResults do
          pushMessage ctx (.toolResult r)
          newMessages.modify (·.push (.toolResult r))
      let turn := { message, toolResults, context := ← ctx.get, newMessages := ← newMessages.get }
      lastTurn := some turn
      let decision ← match config.finishTurn with
        | some finish => finish turn signal
        | none => pure none
      emit (.turnEnd (.assistant message) toolResults)
      if decision == some .stop then
        emit (.agentEnd (← newMessages.get))
        return
      explicitContinuation := decision == some .continue
      pending ← config.getSteeringMessages
      if hasMoreToolCalls || !pending.isEmpty then explicitContinuation := false
    -- The agent would stop here; follow-ups restart the inner loop.
    let followUps ← config.getFollowUpMessages
    if !followUps.isEmpty then
      explicitContinuation := false
      pending := followUps
      continue
    -- No natural request was selected, so honor a continue decision with one context-only turn.
    if explicitContinuation then
      explicitContinuation := false
      continue
    break
  emit (.agentEnd (← newMessages.get))

structure LoopResult where
  /-- Messages this invocation added, as pi's loop returns. -/
  newMessages : Array Message
  /-- The context after the run, for the next prompt. -/
  context : AgentContext

/-- Start a loop with new prompt messages, which are added to the context with events. -/
def runAgentLoop (prompts : Array Message) (context : AgentContext) (config : LoopConfig) (emit : EventSink)
    (signal : AbortSignal) (streamFn : StreamFn) : IO LoopResult := do
  let initial := declareToolChanges context prompts (← nowMs)
  let newMessages ← IO.mkRef initial
  let ctx ← IO.mkRef { context with messages := context.messages ++ initial }
  emit .agentStart
  emit .turnStart
  for m in initial do
    emit (.messageStart m)
    emit (.messageEnd m)
  runLoop ctx newMessages config signal emit streamFn
  return { newMessages := ← newMessages.get, context := ← ctx.get }

/-- Continue from the current context without a new message, e.g. to retry. The last
message must not be an assistant message. -/
def runAgentLoopContinue (context : AgentContext) (config : LoopConfig) (emit : EventSink)
    (signal : AbortSignal) (streamFn : StreamFn) : IO LoopResult := do
  let some last := context.messages.back? | throw <| IO.userError "Cannot continue: no messages in context"
  if last.role == "assistant" then throw <| IO.userError "Cannot continue from message role: assistant"
  let newMessages ← IO.mkRef #[]
  let ctx ← IO.mkRef context
  emit .agentStart
  emit .turnStart
  runLoop ctx newMessages config signal emit streamFn
  return { newMessages := ← newMessages.get, context := ← ctx.get }

end LeanAgent
