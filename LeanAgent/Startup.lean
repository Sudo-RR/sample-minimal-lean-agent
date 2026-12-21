-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.AgentSession

/-! Building an agent session at startup, after pi's `core/sdk.ts` (`createAgentSession`) and the
project-trust decision of `core/project-trust.ts`, MIT; see THIRD-PARTY-LICENSES. -/
namespace LeanAgent
open Lean

/-- A session over `mgr` with its context loaded from the active branch. -/
def AgentSession.create (cfg : SessionConfig) (models : Array Model) (auth : Auth) (model : Option Model)
    (thinking : String) (mgr : SessionManager) (builtinTools : Array AgentTool) (activeTools : List String) :
    IO AgentSession := do
  let noUi : Json → IO Json := fun _ => pure (obj [("cancelled", toJson true)])
  let s : AgentSession := {
    cfg, builtinTools
    models := ← IO.mkRef models
    auth := ← IO.mkRef auth
    model := ← IO.mkRef model
    thinking := ← IO.mkRef thinking
    session := ← IO.mkRef mgr
    extensions := ← IO.mkRef {}
    activeTools := ← IO.mkRef activeTools
    steering := ← IO.mkRef #[]
    followUps := ← IO.mkRef #[]
    pendingBash := ← IO.mkRef #[]
    context := ← IO.mkRef {}
    streaming := ← IO.mkRef false
    signal := ← IO.mkRef (← IO.mkRef false)
    compactionSignal := ← IO.mkRef none
    listeners := ← IO.mkRef #[]
    ui := ← IO.mkRef noUi
    overflowRecovery := ← IO.mkRef false }
  s.reloadContext
  return s

/-- Start extension processes whose actions and UI requests go to the session. -/
def AgentSession.startExtensions (s : AgentSession) (paths : Array String) (hasUI : Bool) (flags : Json)
    (onError : String → IO Unit) : IO Unit := do
  let hooks : ExtensionHostHooks := {
    onAction := fun a => s.handleAction a
    onUiRequest := fun req => do (← s.ui.get) req
    onError }
  s.extensions.set (← ExtensionHost.start paths s.cfg.cwd s.cfg.mode hasUI flags hooks s.cfg.credentials.childEnv)
  s.reloadContext

/-- The nearest saved decision in `<agentDir>/trust.json` for `cwd` or an ancestor. -/
def savedTrust (cwd : String) : IO (Option Bool) := do
  let data ← try readJsonFile s!"{← agentDir}/trust.json" catch _ => pure (obj [])
  let parts := (cwd.splitOn "/").filter (!·.isEmpty)
  for n in (List.range (parts.length + 1)).reverse do
    let dir := "/" ++ "/".intercalate (parts.take n)
    if let some (.bool b) := field? data dir then return some b
  return none

def saveTrust (cwd : String) (trusted : Bool) : IO Unit := do
  let path := s!"{← agentDir}/trust.json"
  let data ← try readJsonFile path catch _ => pure (obj [])
  if let some parent := (System.FilePath.mk path).parent then IO.FS.createDirAll parent
  IO.FS.writeFile path ((data.setObjVal! cwd (toJson trusted)).pretty ++ "\n")

/-- The trust question for `cwd`, with the `resources` that a yes would load (`projectTrustResources`). -/
def trustPromptText (cwd : String) (resources : List String := []) : String :=
  s!"Trust project folder?\n{cwd}\n\nThis allows lean-agent to load the project's settings and resources (.lean-agent/ and .agents/skills) and to run its extension executables." ++
    (if resources.isEmpty then "" else "\n\nFound:\n" ++ "\n".intercalate (resources.map ("  " ++ ·)))

/-- pi's decision order: the CLI flag, then (when the project has resources) the saved decision,
then the `defaultProjectTrust` setting, then `ask` (`none` when there is no UI: untrusted). -/
def resolveProjectTrust (cwd : String) (cli : Option Bool) (globalSettings : Settings) (ask : Option (IO (Option Bool))) :
    IO Bool := do
  if let some b := cli then return b
  unless ← projectRequiresTrust cwd do return true
  if let some b ← savedTrust cwd then return b
  match globalSettings.string? "defaultProjectTrust" with
  | some "always" => return true
  | some "never" => return false
  | _ =>
    let some prompt := ask | return false
    match ← prompt with
    | some b => saveTrust cwd b; return b
    | none => return false

/-- pi's `--list-models` table: available models, filtered by a fuzzy `provider id` match. -/
def listModelsTable (models : Array Model) (search : Option String) : Option String := Id.run do
  let fuzzy (pattern text : String) : Bool := Id.run do
    let t := text.toLower.toList
    let mut rest := t
    for c in pattern.toLower.toList do
      if c == ' ' then continue
      match rest.dropWhile (· != c) with
      | _ :: tail => rest := tail
      | [] => return false
    return true
  let shown := match search with
    | some p => models.filter fun (m : Model) => (p.splitOn " ").all fun part => fuzzy part s!"{m.provider} {m.id}"
    | none => models
  if shown.isEmpty then return none
  let sorted := shown.qsort fun a b => a.provider < b.provider || (a.provider == b.provider && a.id < b.id)
  let rows := #[["provider", "model", "context", "max-out", "thinking", "images"]] ++ sorted.map fun m =>
    [m.provider, m.id, formatTokens m.contextWindow, formatTokens m.maxTokens, if m.reasoning then "yes" else "no",
     if m.input.contains "image" then "yes" else "no"]
  let widths := (List.range 6).map fun i => rows.foldl (fun w r => max w (r[i]!.length)) 0
  let line (r : List String) := ("  ".intercalate ((r.zip widths).map fun (c, w) =>
    c ++ String.ofList (List.replicate (w - c.length) ' '))).trimAsciiEnd.toString
  return some ("\n".intercalate (rows.toList.map line))

end LeanAgent
