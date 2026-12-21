-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.AgentSession

/-! JSON event output and RPC mode, ported from pi (`packages/coding-agent/src/modes/json-event.ts`
and `modes/rpc/rpc-mode.ts`), MIT; see THIRD-PARTY-LICENSES. RPC reads one JSON command per line on
stdin and writes responses and session events as JSON lines on stdout. -/
namespace LeanAgent
open Lean

def CompactionResult.toJson (r : CompactionResult) : Json :=
  obj [("summary", Lean.toJson r.summary), ("firstKeptEntryId", Lean.toJson r.firstKeptEntryId),
    ("tokensBefore", Lean.toJson r.tokensBefore), ("usage", Lean.toJson r.usage),
    ("details", obj [("readFiles", Lean.toJson r.readFiles), ("modifiedFiles", Lean.toJson r.modifiedFiles)])]

/-- pi's `toJsonEvent`: `message_update` carries the usage and the event without the partial message. -/
def sessionEventJson : SessionEvent → Option Json
  | .agent (.messageUpdate m ev) =>
    let usage := match m with | .assistant a => toJson a.usage | _ => .null
    let extra := match ev.type, ev.snapshot.content[ev.contentIndex.getD 0]? with
      | "toolcall_start", some (.toolCall id name _ _) => [("id", toJson id), ("toolName", toJson name)]
      | _, _ => []
    some (obj [("type", toJson "message_update"), ("usage", usage),
      ("assistantMessageEvent", obj ([("type", toJson ev.type)] ++ opt "contentIndex" ev.contentIndex ++ opt "delta" ev.delta ++ extra))])
  | .agent e => some (toJson e)
  | .compactionStart reason => some (obj [("type", toJson "compaction_start"), ("reason", toJson reason)])
  | .compactionEnd reason result err =>
    -- As pi: a cancelled compaction is `aborted` and carries no error message.
    let aborted := err == some compactionCancelled
    some (obj <| [("type", toJson "compaction_end"), ("reason", toJson reason)] ++
      ((result.map fun r => [("result", r.toJson)]).getD []) ++ [("aborted", toJson aborted), ("willRetry", toJson false)] ++
      opt "errorMessage" (if aborted then none else err))
  | .autoRetryStart attempt maxAttempts delayMs err => some (obj [("type", toJson "auto_retry_start"), ("attempt", toJson attempt),
      ("maxAttempts", toJson maxAttempts), ("delayMs", toJson delayMs), ("errorMessage", toJson err)])
  | .autoRetryEnd success attempt err => some (obj <| [("type", toJson "auto_retry_end"), ("success", toJson success),
      ("attempt", toJson attempt)] ++ opt "finalError" err)
  | .queueUpdate steering followUp => some (obj [("type", toJson "queue_update"), ("steering", toJson steering),
      ("followUp", toJson followUp)])
  | _ => none

def Model.toJson (m : Model) : Json :=
  obj [("id", Lean.toJson m.id), ("name", Lean.toJson m.name), ("api", Lean.toJson m.api), ("provider", Lean.toJson m.provider),
    ("baseUrl", Lean.toJson m.baseUrl), ("reasoning", Lean.toJson m.reasoning), ("input", Lean.toJson m.input),
    ("contextWindow", Lean.toJson m.contextWindow), ("maxTokens", Lean.toJson m.maxTokens),
    ("cost", obj [("input", Lean.toJson m.cost.input.toString), ("output", Lean.toJson m.cost.output.toString)])]

/-- Run RPC mode until stdin closes. -/
partial def runRpc (s : AgentSession) : IO Unit := do
  let stdout ← IO.getStdout
  let lock ← Std.Mutex.new ()
  let write (j : Json) : IO Unit := lock.atomically do
    stdout.putStr (j.compress ++ "\n")
    stdout.flush
  let pending ← IO.mkRef (#[] : Array (String × IO.Promise Json))
  -- Extension UI requests go to the client; dialogs wait for `extension_ui_response`.
  s.ui.set fun req => do
    let method := str req "method"
    let id ← uuidv7
    let fields := (["title", "options", "message", "placeholder", "prefill", "timeout"].filterMap fun k => (field? req k).map (k, ·))
    let request := obj <| [("type", toJson "extension_ui_request"), ("id", toJson id), ("method", toJson method)] ++ fields
    if ["select", "confirm", "input", "editor"].contains method then
      let p ← IO.Promise.new
      pending.modify (·.push (id, p))
      write request
      return ((← IO.wait p.result?).getD (obj [("cancelled", toJson true)]))
    write request
    return obj []
  s.subscribe fun e => do
    match e with
    | .notify msg kind => write (obj [("type", toJson "extension_ui_request"), ("id", toJson (← uuidv7)), ("method", toJson "notify"),
        ("message", toJson msg), ("notifyType", toJson kind)])
    | .status key text => write (obj [("type", toJson "extension_ui_request"), ("id", toJson (← uuidv7)), ("method", toJson "setStatus"),
        ("statusKey", toJson key), ("statusText", toJson text)])
    | other => if let some j := sessionEventJson other then write j
  let respond (id : Option Json) (command : String) (data : Option Json := none) : IO Unit :=
    write (obj <| ((id.map fun i => [("id", i)]).getD []) ++ [("type", toJson "response"), ("command", toJson command),
      ("success", toJson true)] ++ ((data.map fun d => [("data", d)]).getD []))
  let fail (id : Option Json) (command : String) (err : String) : IO Unit :=
    write (obj <| ((id.map fun i => [("id", i)]).getD []) ++ [("type", toJson "response"), ("command", toJson command),
      ("success", toJson false), ("error", toJson err)])
  let images (cmd : Json) : Array Content := ((cmd.getObjValAs? (Array Json) "images").toOption.getD #[]).filterMap Content.ofJson?
  let stdin ← IO.getStdin
  -- Prompts started but not yet finished; EOF waits for them.
  let inflight ← IO.mkRef (0 : Nat)
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := (line.dropEndWhile (· == '\n')).toString.dropEndWhile (· == '\r') |>.toString
    let cmd ← match Json.parse line with
      | .ok j => pure j
      | .error e =>
        write (obj [("type", toJson "response"), ("command", toJson "parse"), ("success", toJson false),
          ("error", toJson s!"Failed to parse command: {e}")])
        continue
    if str cmd "type" == "extension_ui_response" then
      let id := str cmd "id"
      if let some (_, p) := (← pending.get).find? (·.1 == id) then
        pending.modify (·.filter (·.1 != id))
        p.resolve cmd
      continue
    let id := field? cmd "id"
    let type := str cmd "type"
    try
      match type with
      | "prompt" =>
        let message := str cmd "message"
        let behavior := (cmd.getObjValAs? String "streamingBehavior").toOption
        let streaming ← s.streaming.get
        if streaming && behavior.isNone then
          fail id "prompt" "Agent is already processing. Specify streamingBehavior ('steer' or 'followUp') to queue the message."
        else if !streaming && (← s.compacting) then fail id "prompt" promptDuringCompaction
        else
          -- As in pi, the prompt runs on its own task and answers when it knows what became of
          -- it. The message may start a run even when one was active a moment ago, and this
          -- thread must go on reading `abort`, `get_state`, and the answers to dialogs.
          inflight.modify (· + 1)
          discard <| IO.asTask (prio := .dedicated) do
            let answered ← IO.mkRef false
            try
              s.prompt message (images cmd) "rpc" behavior fun disposition => do
                answered.set true
                respond id "prompt" (obj [("disposition", toJson disposition)])
            catch e =>
              if ← answered.get then s.emit (.notify (toString e) "error") else fail id "prompt" (toString e)
            finally inflight.modify (· - 1)
      | "steer" | "follow_up" =>
        let behavior := if type == "steer" then "steer" else "followUp"
        let message := Message.user (#[Content.text (str cmd "message")] ++ images cmd) (← nowMs)
        if behavior == "steer" then s.steering.modify (·.push message) else s.followUps.modify (·.push message)
        let (a, b) ← s.queueTexts
        s.emit (.queueUpdate a b)
        respond id type (obj [("disposition", toJson "queued")])
      | "abort" => s.abort; respond id "abort"
      | "clear_queue" =>
        let (a, b) ← s.queueTexts
        s.steering.set #[]; s.followUps.set #[]
        s.emit (.queueUpdate #[] #[])
        respond id "clear_queue" (obj [("steering", toJson a), ("followUp", toJson b)])
      | "new_session" => s.newSession; respond id "new_session" (obj [("cancelled", toJson false)])
      | "get_state" =>
        let st ← (← s.session.get).get
        let (a, b) ← s.queueTexts
        respond id "get_state" (obj <| ((← s.model.get).map fun m => [("model", m.toJson)]).getD [] ++
          [("thinkingLevel", toJson (← s.thinking.get)), ("isStreaming", toJson (← s.streaming.get)), ("isCompacting", toJson (← s.compacting)),
           ("steeringMode", toJson ((s.cfg.settings.string? "steeringMode").getD "one-at-a-time")),
           ("followUpMode", toJson ((s.cfg.settings.string? "followUpMode").getD "one-at-a-time"))] ++
          opt "sessionFile" (if st.persist then st.file else none) ++ [("sessionId", toJson st.id)] ++ opt "sessionName" st.name ++
          [("autoCompactionEnabled", toJson true), ("messageCount", toJson (← s.context.get).messages.size),
           ("pendingMessageCount", toJson (a.size + b.size))])
      | "get_messages" => respond id "get_messages" (obj [("messages", toJson (← s.context.get).messages)])
      | "set_model" =>
        match (← s.models.get).find? fun m => m.provider == str cmd "provider" && m.id == str cmd "modelId" with
        | some m => s.setModel m; respond id "set_model" m.toJson
        | none => fail id "set_model" s!"Model not found: {str cmd "provider"}/{str cmd "modelId"}"
      | "get_available_models" =>
        let auth ← s.auth.get
        let models ← (← s.models.get).filterM fun m => auth.configured m.provider
        respond id "get_available_models" (obj [("models", toJson (models.map (·.toJson)))])
      | "set_thinking_level" => s.setThinking (str cmd "level"); respond id "set_thinking_level"
      | "cycle_thinking_level" =>
        match ← s.model.get with
        | some m =>
          let levels := m.supportedThinkingLevels
          let cur ← s.thinking.get
          let next := levels[((levels.idxOf? cur).map (· + 1)).getD 0 % levels.length]!
          s.setThinking next
          respond id "cycle_thinking_level" (obj [("level", toJson next)])
        | none => respond id "cycle_thinking_level" (some Json.null)
      | "get_available_thinking_levels" =>
        respond id "get_available_thinking_levels" (obj [("levels", toJson (((← s.model.get).map (·.supportedThinkingLevels)).getD ["off"]))])
      | "set_steering_mode" | "set_follow_up_mode" | "set_auto_compaction" | "set_auto_retry" | "abort_retry" | "abort_bash" =>
        respond id type
      | "compact" =>
        -- The run is stopped here, in order with the other commands, and the compaction begins
        -- here when nothing is running, so that a prompt that follows is refused. The compaction
        -- itself runs on its own task, as a prompt does, so that `abort`, `get_state`, and the
        -- answers to dialogs are read meanwhile.
        let claimed ← s.tryBeginManualCompaction
        inflight.modify (· + 1)
        discard <| IO.asTask (prio := .dedicated) do
          try
            match ← s.compact (cmd.getObjValAs? String "customInstructions").toOption "manual" claimed (aborted := true) with
            | some r => respond id "compact" r.toJson
            | none => fail id "compact" "Nothing to compact (session too small)"
          catch e => fail id "compact" (toString e)
          finally
            -- A message that was answered `queued` while the run was stopping starts its run now.
            s.deliverQueued
            inflight.modify (· - 1)
      | "bash" =>
        let tool := bashTool s.cfg.cwd s.cfg.credentials.childEnv
        let command := str cmd "command"
        let r ← try tool.execute "rpc-bash" (obj [("command", toJson command)]) (← IO.mkRef false) fun _ => pure ()
          catch e => pure { content := #[.text (toString e)], isError := true }
        let output := contentText r.content
        let exclude := (cmd.getObjValAs? Bool "excludeFromContext").toOption.getD false
        s.recordBashResult command output (if r.isError then 1 else 0) exclude
        respond id "bash" (obj [("output", toJson output), ("exitCode", toJson (if r.isError then 1 else 0)),
          ("cancelled", toJson false), ("truncated", toJson false)])
      | "get_session_stats" =>
        let msgs := (← s.context.get).messages
        let st ← (← s.session.get).get
        let usage := msgs.foldl (init := ({} : Usage)) fun u m => match m with
          | .assistant a =>
            let cost := { u.cost with total := u.cost.total + a.usage.cost.total }
            { u with input := u.input + a.usage.input, output := u.output + a.usage.output
                     cacheRead := u.cacheRead + a.usage.cacheRead, cacheWrite := u.cacheWrite + a.usage.cacheWrite, cost }
          | _ => u
        let count (r : String) := (msgs.filter (·.role == r)).size
        respond id "get_session_stats" (obj <| opt "sessionFile" st.file ++ [("sessionId", toJson st.id),
          ("userMessages", toJson (count "user")), ("assistantMessages", toJson (count "assistant")),
          ("toolResults", toJson (count "toolResult")), ("totalMessages", toJson msgs.size),
          ("tokens", obj [("input", toJson usage.input), ("output", toJson usage.output), ("cacheRead", toJson usage.cacheRead),
            ("cacheWrite", toJson usage.cacheWrite), ("total", toJson (usage.input + usage.output + usage.cacheRead + usage.cacheWrite))]),
          ("cost", toJson usage.cost.total)])
      | "switch_session" => s.switchSession (str cmd "sessionPath"); respond id "switch_session" (obj [("cancelled", toJson false)])
      | "fork" =>
        let text ← s.fork (str cmd "entryId") true
        respond id "fork" (obj <| opt "text" text ++ [("cancelled", toJson false)])
      | "clone" =>
        let some leaf := (← (← s.session.get).get).leaf | fail id "clone" "Cannot clone session: no current entry selected"; continue
        discard <| s.fork leaf false
        respond id "clone" (obj [("cancelled", toJson false)])
      | "get_fork_messages" =>
        let st ← (← s.session.get).get
        let ms := st.entries.filterMap fun e => e.message?.bind fun m =>
          if str m "role" == "user" then some (obj [("entryId", toJson e.id),
            ("text", toJson (String.join (((m.getObjValAs? (Array Json) "content").toOption.getD #[]).filterMap
              (·.getObjValAs? String "text" |>.toOption)).toList))]) else none
        respond id "get_fork_messages" (obj [("messages", toJson ms)])
      | "get_entries" =>
        let st ← (← s.session.get).get
        let all : Array Entry := st.entries
        let entries := match (cmd.getObjValAs? String "since").toOption with
          | some since => match all.findIdx? (fun (e : Entry) => e.id == since) with
            | some i => some (all.extract (i + 1) all.size)
            | none => none
          | none => some all
        match entries with
        | some es => respond id "get_entries" (obj [("entries", toJson (es.map (·.json))), ("leafId", toJson st.leaf)])
        | none => fail id "get_entries" s!"Entry not found: {str cmd "since"}"
      | "get_last_assistant_text" =>
        let last := (← s.context.get).messages.toList.reverse.findSome? fun | .assistant a => some (contentText a.content) | _ => none
        respond id "get_last_assistant_text" (obj [("text", toJson last)])
      | "set_session_name" =>
        let name := (str cmd "name").trimAscii.toString
        if name.isEmpty then fail id "set_session_name" "Session name cannot be empty"
        else
          discard <| (← s.session.get).appendSessionInfo name
          write (obj [("type", toJson "session_info_changed"), ("name", toJson name)])
          respond id "set_session_name"
      | "get_commands" =>
        let ext := (← (← s.extensions.get).commands).map fun (_, c) =>
          obj [("name", toJson c.name), ("description", toJson c.description), ("source", toJson "extension")]
        let prompts := s.cfg.templates.map fun t => obj [("name", toJson t.name), ("description", toJson t.description),
          ("source", toJson "prompt"), ("sourceInfo", obj [("path", toJson t.path)])]
        let skills := s.cfg.skills.map fun k => obj [("name", toJson s!"skill:{k.name}"), ("description", toJson k.description),
          ("source", toJson "skill"), ("sourceInfo", obj [("path", toJson k.filePath)])]
        respond id "get_commands" (obj [("commands", toJson (ext ++ prompts ++ skills))])
      | other => fail id other s!"Unknown command: {other}"
    catch e => fail id type (toString e)
  -- Let a running prompt finish before exiting.
  while (← inflight.get) > 0 || (← s.streaming.get) do IO.sleep 50

end LeanAgent
