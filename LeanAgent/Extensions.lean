-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Loop
import LeanAgent.Settings
import Std.Sync.Mutex

/-! Extensions as external processes, after pi's extension API
(`packages/coding-agent/src/core/extensions/`), MIT; see THIRD-PARTY-LICENSES. pi loads TypeScript
modules; lean-agent runs any executable and talks to it with JSON lines over its stdin/stdout. The
protocol keeps the parts of pi's API that are data, so handlers can be written in any language.

Host to extension:
- `{"type":"init","protocolVersion":1,"cwd","mode","hasUI","flags"}` once, at startup.
- `{"type":"event","id","event":{"type":<pi event>,...}}` for subscribed events, awaited in load
  order; reply `{"type":"event_result","id","result":<pi's handler return or null>}`.
- `{"type":"execute_tool","id","toolCallId","name","args"}`; reply with optional
  `{"type":"tool_update","id","partialResult"}` lines, then `{"type":"tool_result","id","result"}`
  or `{"type":"tool_error","id","message"}`.
- `{"type":"command","id","name","args"}`; reply `{"type":"command_done","id"}`.
- `{"type":"ui_response","id","value"|"confirmed"|"cancelled"}` answering a `ui_request`.
- `{"type":"shutdown"}` before the host exits.

Extension to host, any time:
- registration: `register_tool` (`tool`: name, label, description, parameters, promptSnippet,
  promptGuidelines, executionMode), `register_command` (name, description), `register_flag`
  (name, flagType, default), `subscribe` (events), then `ready` to finish startup;
- actions: `send_message` (message, options), `send_user_message` (content, options),
  `append_entry` (customType, data), `set_session_name` (name), `set_active_tools` (toolNames),
  `set_model` (provider, modelId), `set_thinking_level` (level), `notify` (message, notifyType),
  `set_status` (key, text), `abort`;
- `ui_request` (id, method `select`/`confirm`/`input`/`editor`, title, options, message,
  placeholder, prefill), answered by the mode's UI. -/
namespace LeanAgent
open Lean

structure ExtensionTool where
  tool : Tool
  label : String
  promptSnippet : Option String := none
  promptGuidelines : List String := []
  executionMode : Option ToolExecutionMode := none

structure ExtensionCommand where
  name : String
  description : String := ""

/-- An action an extension asked the host to perform. -/
structure ExtensionAction where
  extension : String
  json : Json

structure Extension where
  path : String
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .inherit }
  stdin : IO.FS.Handle
  writeLock : Std.Mutex Unit
  pending : IO.Ref (Array (String × IO.Promise Json))
  tools : IO.Ref (Array ExtensionTool)
  commands : IO.Ref (Array ExtensionCommand)
  flags : IO.Ref (Array (String × String × Json))
  events : IO.Ref (Array String)
  ready : IO.Promise Unit
  alive : IO.Ref Bool
  nextId : IO.Ref Nat

/-- Host callbacks: actions and UI requests from extensions, and error reports. -/
structure ExtensionHostHooks where
  onAction : ExtensionAction → IO Unit := fun _ => pure ()
  /-- Answer a `ui_request`; `none` means no UI (the request gets its default). -/
  onUiRequest : Json → IO Json := fun _ => pure (obj [("cancelled", toJson true)])
  onError : String → IO Unit := fun msg => IO.eprintln msg

def Extension.send (e : Extension) (msg : Json) : IO Unit := do
  unless ← e.alive.get do return
  try
    e.writeLock.atomically do
      e.stdin.putStr (msg.compress ++ "\n")
      e.stdin.flush
  catch _ => e.alive.set false

/-- Send a request and wait for the reply carrying the same id. -/
def Extension.request (e : Extension) (msg : Json) (onLine : Json → IO Unit := fun _ => pure ()) : IO Json := do
  unless ← e.alive.get do throw <| IO.userError s!"Extension {e.path} is not running"
  let id := toString (← e.nextId.modifyGet fun n => (n, n + 1))
  let promise ← IO.Promise.new
  e.pending.modify (·.push (id, promise))
  let _ := onLine
  e.send (msg.setObjVal! "id" (toJson id))
  let result ← IO.wait promise.result?
  match result with
  | some r => return r
  | none => throw <| IO.userError s!"Extension {e.path} exited"

private def parseTool (j : Json) : Option ExtensionTool := do
  let name ← (j.getObjValAs? String "name").toOption
  let parameters := (field? j "parameters").getD (obj [("type", toJson "object"), ("properties", obj [])])
  let mode := match (j.getObjValAs? String "executionMode").toOption with
    | some "sequential" => some ToolExecutionMode.sequential
    | some "parallel" => some .parallel
    | _ => none
  return { tool := { name, description := str j "description", parameters }, label := str j "label" name,
           promptSnippet := (j.getObjValAs? String "promptSnippet").toOption,
           promptGuidelines := ((j.getObjValAs? (List String) "promptGuidelines").toOption).getD [], executionMode := mode }

/-- Tool-update callbacks for in-flight tool calls, keyed by request id. -/
initialize toolUpdateSinks : IO.Ref (Array (String × (Json → IO Unit))) ← IO.mkRef #[]

private partial def readLoop (e : Extension) (hooks : ExtensionHostHooks) : IO Unit := do
  let line ← e.child.stdout.getLine
  if line.isEmpty then
    e.alive.set false
    discard <| e.ready.resolve ()
    for (_, p) in ← e.pending.get do p.resolve .null
    return
  match Json.parse line with
  | .error _ => hooks.onError s!"Extension {e.path} sent invalid JSON: {line.trimAscii}"
  | .ok msg =>
    let id := (msg.getObjValAs? String "id").toOption.getD ""
    match str msg "type" with
    | "register_tool" =>
      if let some t := (field? msg "tool").bind parseTool then
        e.tools.modify fun ts => (ts.filter (·.tool.name != t.tool.name)).push t
    | "register_command" =>
      e.commands.modify (·.push { name := str msg "name", description := str msg "description" })
    | "register_flag" => e.flags.modify (·.push (str msg "name", str msg "flagType" "boolean", (field? msg "default").getD .null))
    | "subscribe" => e.events.modify (· ++ ((msg.getObjValAs? (Array String) "events").toOption.getD #[]))
    | "ready" => e.ready.resolve ()
    | "event_result" | "tool_result" | "tool_error" | "command_done" | "state" =>
      let ps ← e.pending.get
      if let some (_, p) := ps.find? (·.1 == id) then
        e.pending.modify (·.filter (·.1 != id))
        p.resolve msg
    | "tool_update" =>
      if let some (_, sink) := (← toolUpdateSinks.get).find? (·.1 == id) then sink ((field? msg "partialResult").getD (obj []))
    | "ui_request" =>
      let e' := e
      discard <| IO.asTask (prio := .dedicated) do
        let answer ← hooks.onUiRequest msg
        e'.send ((answer.setObjVal! "type" (toJson "ui_response")).setObjVal! "id" (toJson id))
    | _ => hooks.onAction { extension := e.path, json := msg }
  readLoop e hooks

/-- Start an extension process, send `init`, and wait (up to 10 s) for `ready`. `env` is applied
on top of the inherited environment, as for `bashTool`. -/
def Extension.start (path cwd mode : String) (hasUI : Bool) (flags : Json) (hooks : ExtensionHostHooks)
    (env : Array (String × Option String)) : IO Extension := do
  let child ← IO.Process.spawn { cmd := path, cwd := some cwd, env, stdin := .piped, stdout := .piped, stderr := .inherit }
  let (stdin, child) ← child.takeStdin
  let writeLock ← Std.Mutex.new ()
  let pending ← IO.mkRef #[]
  let tools ← IO.mkRef #[]
  let commands ← IO.mkRef #[]
  let flagList ← IO.mkRef #[]
  let events ← IO.mkRef #[]
  let ready ← IO.Promise.new
  let alive ← IO.mkRef true
  let nextId ← IO.mkRef 0
  let e : Extension := { path, child, stdin, writeLock, pending, tools, commands, flags := flagList, events, ready, alive, nextId }
  discard <| IO.asTask (readLoop e hooks) .dedicated
  e.send (obj [("type", toJson "init"), ("protocolVersion", toJson 1), ("cwd", toJson cwd), ("mode", toJson mode),
    ("hasUI", toJson hasUI), ("flags", flags)])
  let deadline := (← IO.monoMsNow) + 10000
  repeat
    if ← IO.hasFinished e.ready.result? then break
    if (← IO.monoMsNow) > deadline then
      hooks.onError s!"Extension {path} did not send ready within 10 seconds"
      break
    IO.sleep 10
  return e

structure ExtensionHost where
  extensions : Array Extension := #[]
  hooks : ExtensionHostHooks := {}

/-- Executables in a directory, sorted by name (pi's load order is unsorted; this is deterministic). -/
def extensionFilesIn (dir : String) : IO (Array String) := do
  unless ← System.FilePath.isDir dir do return #[]
  let entries ← System.FilePath.readDir dir
  let files ← entries.filterMapM fun e => do
    if e.fileName.startsWith "." then return none
    let md ← e.path.metadata
    if md.type != .file then return none
    let x ← IO.Process.output { cmd := "/bin/test", args := #["-x", e.path.toString] }
    return if x.exitCode == 0 then some e.path.toString else none
  return files.qsort (· < ·)

/-- CLI `-e` paths, then `<agentDir>/lean-extensions/`, then the project's `.lean-agent/lean-extensions/`
when `projectTrusted`, then the `leanExtensions` setting. -/
def discoverExtensions (cliPaths : List String) (cwd : String) (settings : Settings) (projectTrusted : Bool)
    (noDiscovery : Bool) : IO (Array String) := do
  let mut paths := cliPaths.toArray
  unless noDiscovery do
    paths := paths ++ (← extensionFilesIn s!"{← agentDir}/lean-extensions")
    if projectTrusted then
      if let some dir ← projectConfigDir cwd then paths := paths ++ (← extensionFilesIn s!"{dir}/lean-extensions")
    paths := paths ++ (settings.strings "leanExtensions").toArray
  return paths.toList.eraseDups.toArray

def ExtensionHost.start (paths : Array String) (cwd mode : String) (hasUI : Bool) (flags : Json)
    (hooks : ExtensionHostHooks) (env : Array (String × Option String)) : IO ExtensionHost := do
  let mut exts := #[]
  for p in paths do
    try exts := exts.push (← Extension.start p cwd mode hasUI flags hooks env)
    catch e => hooks.onError s!"Failed to load extension \"{p}\": {e}"
  return { extensions := exts, hooks }

/-- Dispatch an event to each subscribed extension in load order, threading `combine` through the
replies (pi's chaining); a reply that `combine` marks final stops the dispatch. -/
def ExtensionHost.dispatch (h : ExtensionHost) (event : Json) (init : α)
    (combine : α → Json → α × Bool := fun a _ => (a, false)) : IO α := do
  let type := str event "type"
  let mut acc := init
  for e in h.extensions do
    unless (← e.alive.get) && (← e.events.get).contains type do continue
    try
      let reply ← e.request (obj [("type", toJson "event"), ("event", event)])
      let result := (field? reply "result").getD .null
      if result == .null then continue
      let (acc', stop) := combine acc result
      acc := acc'
      if stop then break
    catch err => h.hooks.onError s!"Extension error ({e.path}): {err}"
  return acc

def ExtensionHost.notify (h : ExtensionHost) (event : Json) : IO Unit := discard <| h.dispatch event ()

def ExtensionHost.subscribed (h : ExtensionHost) (type : String) : IO Bool :=
  h.extensions.anyM fun e => do return (← e.alive.get) && (← e.events.get).contains type

/-- Extension tools as agent tools, executed through the protocol. -/
def ExtensionHost.agentTools (h : ExtensionHost) : IO (Array (AgentTool × ExtensionTool)) := do
  let mut out := #[]
  for e in h.extensions do
    for t in ← e.tools.get do
      if out.any (·.1.name == t.tool.name) then continue
      let tool : AgentTool := {
        tool := t.tool, label := t.label, executionMode := t.executionMode
        execute := fun toolCallId args signal onUpdate => do
          let _ := signal
          let id := toString (← e.nextId.modifyGet fun n => (n, n + 1))
          let promise ← IO.Promise.new
          e.pending.modify (·.push (id, promise))
          toolUpdateSinks.modify (·.push (id, fun p => onUpdate { content := (((p.getObjValAs? (Array Json) "content").toOption.getD #[]).filterMap
            fun c => if str c "type" == "text" then some (Content.text (str c "text")) else none), details := (field? p "details").getD (obj []) }))
          e.send (obj [("type", toJson "execute_tool"), ("id", toJson id), ("toolCallId", toJson toolCallId),
            ("name", toJson t.tool.name), ("args", args)])
          let reply ← IO.wait promise.result?
          toolUpdateSinks.modify (·.filter (·.1 != id))
          let some reply := reply | throw <| IO.userError s!"Extension {e.path} exited during {t.tool.name}"
          if str reply "type" == "tool_error" then throw <| IO.userError (str reply "message")
          let r := (field? reply "result").getD (obj [])
          let content := ((r.getObjValAs? (Array Json) "content").toOption.getD #[]).filterMap fun c =>
            match str c "type" with
            | "text" => some (Content.text (str c "text"))
            | "image" => some (Content.image (str c "data") (str c "mimeType"))
            | _ => none
          return { content, details := (field? r "details").getD (obj []),
                   isError := (r.getObjValAs? Bool "isError").toOption.getD false,
                   terminate := (r.getObjValAs? Bool "terminate").toOption.getD false } }
      out := out.push (tool, t)
  return out

def ExtensionHost.commands (h : ExtensionHost) : IO (Array (Extension × ExtensionCommand)) := do
  let mut out := #[]
  for e in h.extensions do
    for c in ← e.commands.get do out := out.push (e, c)
  return out

/-- Run an extension command; returns false when no extension owns `name`. -/
def ExtensionHost.runCommand (h : ExtensionHost) (name args : String) : IO Bool := do
  for (e, c) in ← h.commands do
    if c.name == name then
      try discard <| e.request (obj [("type", toJson "command"), ("name", toJson name), ("args", toJson args)])
      catch err => h.hooks.onError s!"Extension error (command:{name}): {err}"
      return true
  return false

def ExtensionHost.shutdown (h : ExtensionHost) : IO Unit := do
  for e in h.extensions do
    e.send (obj [("type", toJson "shutdown")])
    try e.stdin.flush catch _ => pure ()
  for e in h.extensions do
    -- A second `tryWait` after the child is reaped fails with ECHILD, so remember the exit.
    let mut exited := false
    for _ in [:50] do
      if (← try e.child.tryWait catch _ => pure (some 0)).isSome then exited := true; break
      IO.sleep 10
    unless exited do try e.child.kill catch _ => pure ()

end LeanAgent
