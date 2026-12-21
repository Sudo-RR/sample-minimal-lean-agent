-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent

open LeanAgent Lean

def usage := "lean-agent [options] [message...]

A minimal coding agent harness in Lean, ported from pi: Amazon Bedrock, Anthropic, OpenAI, Google Gemini, and
OpenAI-compatible providers, with sessions, compaction, skills, prompt templates, extensions,
an interactive TUI, and print, JSON, and RPC modes.

Modes:
  (default)                      Interactive TUI
  -p, --print                    Non-interactive mode: process prompt and exit
                                 (also when stdin or stdout is not a terminal)
  --mode text|json|rpc           Output mode: text (default), json (event lines), or rpc

Models:
  --provider <name>              Provider to search for --model (requires --model)
  --model <pattern>              Model pattern or ID (supports \"provider/id\" and optional \":<thinking>\")
  --api-key <key>                API key (defaults to env vars)
  --thinking <level>             Set thinking level: off, minimal, low, medium, high, xhigh, max
  --max-tokens <n>               Output token cap (default: the model's, capped at 32000 for Claude)
  --list-models [search]         List available models (with optional fuzzy search)
  --refresh-models               Refresh the model catalog from pi.dev before starting
  --offline                      Do not refresh the model catalog or download rg and fd (also LEAN_AGENT_OFFLINE=1)
  --base-url <url>               Override the model's endpoint (Bedrock: a VPC endpoint or proxy)
  --region <region>              AWS region for Bedrock
  --profile <name>               AWS profile for Bedrock

Sessions:
  --continue, -c                 Continue the most recent session for the current directory
  --resume, -r                   Pick a session to resume
  --session <path|id>            Open a session by file path or full/partial ID
  --fork <path|id>               Fork a session by file path or full/partial ID into the current directory
  --session-dir <dir>            Directory for session storage and lookup
  --no-session                   Don't save session (ephemeral)
  --name, -n <name>              Set session display name

Resources:
  --tools <list>                 Comma-separated tools: read, bash, edit, write, grep, find, ls
                                 (default read,bash,edit,write)
  --no-tools                     Disable all built-in tools
  --system-prompt <text>         Replace the default system prompt
  --append-system-prompt <text>  Append text to the system prompt
  -nc, --no-context-files        Do not load AGENTS.md or CLAUDE.md files
  -e, --extension <path>         Load an extension executable (repeatable)
  -ne, --no-extensions           Do not discover extensions (explicit -e paths still load)
  --skill <path>                 Load a skill file or directory (repeatable)
  --no-skills                    Do not discover skills
  --prompt-template <path>       Load a prompt template file or directory (repeatable)
  --no-prompt-templates          Do not discover prompt templates
  -a, --approve / -na, --no-approve
                                 Trust / do not trust the project's resources (.lean-agent/, .agents/skills)
  -h, --help                     Show this help
  -v, --version                  Show the version

Environment:
  LEAN_AGENT_DIR            Agent directory (default ~/.lean-agent)
  LEAN_AGENT_SESSION_DIR    Session storage directory (overridden by --session-dir)
  ANTHROPIC_API_KEY, OPENAI_API_KEY, GEMINI_API_KEY, ...   Provider API keys
  AWS_PROFILE, AWS_REGION, AWS_BEARER_TOKEN_BEDROCK        Amazon Bedrock auth
"

structure Cli where
  print : Bool := false
  mode : Option String := none
  provider : Option String := none
  model : Option String := none
  apiKey : Option String := none
  thinking : Option String := none
  maxTokens : Option Nat := none
  baseUrl : Option String := none
  region : Option String := none
  profile : Option String := none
  listModels : Option (Option String) := none
  refreshModels : Bool := false
  offline : Bool := false
  continueRecent : Bool := false
  resume : Bool := false
  session : Option String := none
  fork : Option String := none
  sessionDir : Option String := none
  noSession : Bool := false
  name : Option String := none
  tools : Option (List String) := none
  systemPrompt : Option String := none
  appendSystemPrompt : List String := []
  contextFiles : Bool := true
  extensions : List String := []
  noExtensions : Bool := false
  skills : List String := []
  noSkills : Bool := false
  templates : List String := []
  noTemplates : Bool := false
  approve : Option Bool := none
  messages : Array String := #[]
  /-- Unknown `--name [value]` options, for extension flags. -/
  flags : List (String × Json) := []
  warnings : Array String := #[]
  help : Bool := false
  version : Bool := false

def takesValue (v : String) : Bool := !v.startsWith "-" && !v.startsWith "@"

partial def parseArgs : List String → Cli → Except String Cli
  | [], c => pure c
  | "--" :: rest, c => pure { c with messages := c.messages ++ rest.toArray }
  | "-p" :: rest, c | "--print" :: rest, c => parseArgs rest { c with print := true }
  | "-h" :: rest, c | "--help" :: rest, c => parseArgs rest { c with help := true }
  | "-v" :: rest, c | "--version" :: rest, c => parseArgs rest { c with version := true }
  | "--no-tools" :: rest, c => parseArgs rest { c with tools := some [] }
  | "-nc" :: rest, c | "--no-context-files" :: rest, c => parseArgs rest { c with contextFiles := false }
  | "--mode" :: m :: rest, c =>
    if ["text", "json", "rpc"].contains m then parseArgs rest { c with mode := some m }
    else throw s!"Invalid mode \"{m}\". Valid values: text, json, rpc"
  | ["--mode"], _ => throw "--mode requires text, json, or rpc"
  | "--provider" :: v :: rest, c => parseArgs rest { c with provider := some v }
  | "--model" :: v :: rest, c => parseArgs rest { c with model := some v }
  | "--api-key" :: v :: rest, c => parseArgs rest { c with apiKey := some v }
  | "--thinking" :: v :: rest, c =>
    if thinkingLevels.contains v then parseArgs rest { c with thinking := some v }
    else
      let w := s!"Invalid thinking level \"{v}\". Valid values: {", ".intercalate thinkingLevels}"
      parseArgs rest { c with warnings := c.warnings.push w }
  | "--max-tokens" :: v :: rest, c => match v.toNat? with
    | some n => parseArgs rest { c with maxTokens := some n }
    | none => throw "--max-tokens requires a nonnegative integer"
  | "--base-url" :: v :: rest, c => parseArgs rest { c with baseUrl := some v }
  | "--region" :: v :: rest, c => parseArgs rest { c with region := some v }
  | "--profile" :: v :: rest, c => parseArgs rest { c with profile := some v }
  | "--list-models" :: rest, c => match rest with
    | v :: more => if takesValue v then parseArgs more { c with listModels := some (some v) }
      else parseArgs rest { c with listModels := some none }
    | [] => pure { c with listModels := some none }
  | "--refresh-models" :: rest, c => parseArgs rest { c with refreshModels := true }
  | "--offline" :: rest, c => parseArgs rest { c with offline := true }
  | "-c" :: rest, c | "--continue" :: rest, c => parseArgs rest { c with continueRecent := true }
  | "-r" :: rest, c | "--resume" :: rest, c => parseArgs rest { c with resume := true }
  | "--session" :: v :: rest, c => parseArgs rest { c with session := some v }
  | "--fork" :: v :: rest, c => parseArgs rest { c with fork := some v }
  | "--session-dir" :: v :: rest, c => parseArgs rest { c with sessionDir := some v }
  | "--no-session" :: rest, c => parseArgs rest { c with noSession := true }
  | "-n" :: v :: rest, c | "--name" :: v :: rest, c => parseArgs rest { c with name := some v }
  | ["-n"], _ | ["--name"], _ => throw "--name requires a value"
  | "--tools" :: v :: rest, c =>
    let names := (v.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    parseArgs rest { c with tools := some names }
  | "--system-prompt" :: v :: rest, c => parseArgs rest { c with systemPrompt := some v }
  | "--append-system-prompt" :: v :: rest, c =>
    parseArgs rest { c with appendSystemPrompt := c.appendSystemPrompt ++ [v] }
  | "-e" :: v :: rest, c | "--extension" :: v :: rest, c => parseArgs rest { c with extensions := c.extensions ++ [v] }
  | "-ne" :: rest, c | "--no-extensions" :: rest, c => parseArgs rest { c with noExtensions := true }
  | "--skill" :: v :: rest, c => parseArgs rest { c with skills := c.skills ++ [v] }
  | "--no-skills" :: rest, c | "-ns" :: rest, c => parseArgs rest { c with noSkills := true }
  | "--prompt-template" :: v :: rest, c => parseArgs rest { c with templates := c.templates ++ [v] }
  | "--no-prompt-templates" :: rest, c | "-np" :: rest, c => parseArgs rest { c with noTemplates := true }
  | "-a" :: rest, c | "--approve" :: rest, c => parseArgs rest { c with approve := some true }
  | "-na" :: rest, c | "--no-approve" :: rest, c => parseArgs rest { c with approve := some false }
  | flag :: rest, c =>
    if flag.startsWith "--" && flag.length > 2 then
      -- pi's unknown-flag rule: `--name=value`, `--name value`, or `--name` alone (true).
      let body := (flag.drop 2).toString
      match body.splitOn "=" with
      | name :: v :: more => parseArgs rest { c with flags := c.flags ++ [(name, toJson ("=".intercalate (v :: more)))] }
      | _ => match rest with
        | v :: more => if takesValue v then parseArgs more { c with flags := c.flags ++ [(body, toJson v)] }
          else parseArgs rest { c with flags := c.flags ++ [(body, toJson true)] }
        | [] => pure { c with flags := c.flags ++ [(body, toJson true)] }
    else if flag.startsWith "-" && flag != "-" then throw s!"Unknown option: {flag}"
    else parseArgs rest { c with messages := c.messages.push flag }

partial def readAll (stream : IO.FS.Stream) (acc : String := "") : IO String := do
  let line ← stream.getLine
  if line.isEmpty then return acc else readAll stream (acc ++ line)

def yellowText (s : String) : String := s!"\x1b[33m{s}\x1b[39m"

/-- A `[y/N]` question on the terminal, before the TUI takes over. -/
def askYesNo (question : String) : IO Bool := do
  let out ← IO.getStdout
  out.putStr s!"{question} [y/N] "
  out.flush
  let answer := (← (← IO.getStdin).getLine).trimAscii.toString.toLower
  return answer == "y" || answer == "yes"

def noModelsMessage :=
  "No models available. Set a provider API key (for example ANTHROPIC_API_KEY or OPENAI_API_KEY), configure AWS credentials for Amazon Bedrock, or add models to models.json."

def expandHome (p : String) : IO String := do
  if p == "~" || p.startsWith "~/" then return ((← IO.getEnv "HOME").getD "") ++ (p.drop 1).toString
  return p

/-- pi's print-mode result: the final assistant message's text, or its error. On a terminal the
text is `plainText`, so it cannot drive the terminal; piped output is unchanged. -/
def printResult (messages : Array LeanAgent.Message) (stdoutTty : Bool) : IO UInt32 := do
  let some (.assistant m) := messages.back? | return 0
  if m.stopReason == .error || m.stopReason == .aborted then
    IO.eprintln (plainText (m.errorMessage.getD s!"Request {m.stopReason}"))
    return 1
  for c in m.content do
    if let .text t := c then IO.print ((if stdoutTty then plainText t else t) ++ "\n")
  if m.stopReason == .length then
    IO.eprintln "Response was truncated: the model reached its output token limit."
    return 1
  return 0

/-- A start-up warning on stderr. Its text can come from a session file, the stored model catalog,
or a project's files, so it is written as `plainText` and cannot drive the terminal. -/
def warn (text : String) : IO Unit := IO.eprintln (yellowText (plainText s!"Warning: {text}"))

/-- Resolve `--model` (pi's `resolveCliModel`); returns the model and a `:<level>` suffix. -/
def resolveCliModel (cli : Cli) (text : String) (models : Array Model) (usable : String → Bool) :
    IO (Model × Option String) := do
  if models.isEmpty then throw <| IO.userError "No models available. Check your installation or add models to models.json."
  let providers := (models.map (·.provider)).toList.eraseDups
  let provider ← match cli.provider with
    | some p => match providers.find? (·.toLower == p.toLower) with
      | some q => pure (some q)
      | none => throw <| IO.userError s!"Unknown provider \"{p}\". Use --list-models to see available providers/models."
    | none => pure none
  let usableFn : String → Bool := if cli.apiKey.isSome then fun _ => false else usable
  match resolveModelReference text models usableFn provider with
  | .found m level => return (m, level)
  | .ambiguous cs =>
    let names := (cs.map fun m => s!"{m.provider}/{m.id}").eraseDups.mergeSort (· ≤ ·)
    let authed := ((cs.map (·.provider)).eraseDups.filter usable).length
    let hint := if cli.apiKey.isSome then "--api-key does not choose a provider."
      else if authed == 0 then "No matching provider is authenticated." else "More than one matching provider is authenticated."
    throw <| IO.userError s!"Model \"{text}\" is ambiguous across providers: {", ".intercalate names}. {hint} Use --provider or provider/model."
  | .notFound =>
    -- pi's custom-id fallback for a named provider: clone its default model under the new id.
    let target := match provider with
      | some p => some (p, text)
      | none => splitProviderPrefix text models
    let some (p, id) := target | throw <| IO.userError s!"Model \"{text}\" not found. Use --list-models to see available models."
    let base := ((defaultModelPerProvider.lookup p).bind fun d => models.find? fun m => m.provider == p && m.id == d) <|>
      models.find? (·.provider == p)
    let some b := base | throw <| IO.userError s!"Model \"{text}\" not found. Use --list-models to see available models."
    warn s!"Model \"{id}\" not found for provider \"{p}\". Using custom model id."
    let reasoning := b.reasoning || cli.thinking.any (· != "off")
    return ({ b with id, name := id, reasoning }, none)

def main (args : List String) : IO UInt32 := do
  let s? ← IO.mkRef (none : Option AgentSession)
  try
    let cli ← IO.ofExcept ((parseArgs args {}).mapError IO.userError)
    if cli.help then IO.print usage; return (0 : UInt32)
    if cli.version then IO.println leanAgentVersion; return (0 : UInt32)
    for w in cli.warnings do warn w
    let cwd := (← IO.currentDir).toString
    let stdinTty ← (← IO.getStdin).isTty
    let stdoutTty ← (← IO.getStdout).isTty
    let mode := match cli.mode with
      | some "rpc" => "rpc"
      | some "json" => "json"
      | _ => if cli.print || !stdinTty || !stdoutTty then "print" else "tui"
    let envOffline := ((← IO.getEnv "LEAN_AGENT_OFFLINE").map String.toLower).getD ""
    let offline := cli.offline || ["1", "true", "yes"].contains envOffline
    -- Flag combinations pi rejects.
    if cli.fork.isSome then
      let clash := [("--session", cli.session.isSome), ("--continue", cli.continueRecent), ("--resume", cli.resume),
        ("--no-session", cli.noSession)].filter (·.2) |>.map (·.1)
      unless clash.isEmpty do throw <| IO.userError s!"--fork cannot be combined with {", ".intercalate clash}"
    if cli.provider.isSome && cli.model.isNone then
      throw <| IO.userError s!"--provider requires --model (for example: --provider {cli.provider.get!} --model <pattern>)"
    if cli.resume && mode != "tui" then throw <| IO.userError "--resume needs the interactive TUI"
    -- Project trust gates project settings, skills, prompts, and extensions.
    let globalSettings ← loadSettings cwd (trusted := false)
    let ask : Option (IO (Option Bool)) := if mode == "tui" then some do
        IO.println (trustPromptText (fieldText cwd) ((← projectTrustResources cwd).map fieldText))
        return some (← askYesNo "Trust this folder?")
      else none
    let trusted ← resolveProjectTrust cwd cli.approve globalSettings ask
    let settings ← loadSettings cwd trusted
    -- Models and credentials.
    if cli.refreshModels then
      if offline then warn "--refresh-models is skipped: --offline or LEAN_AGENT_OFFLINE is set"
      else
        let n ← refreshCatalog true
        IO.eprintln s!"Refreshed {n} provider catalogs"
    let (models, customKeys) ← loadModels
    let auth0 : Auth := { (← loadAuth) with custom := customKeys }
    let providers := (models.map (·.provider)).toList.eraseDups
    let configured ← providers.filterM auth0.configured
    let usable (p : String) : Bool := configured.contains p
    if let some search := cli.listModels then
      let available := models.filter (usable ·.provider)
      if available.isEmpty then IO.println noModelsMessage; return (0 : UInt32)
      let shown := if stdoutTty then available.map fun m => { m with provider := fieldText m.provider, id := fieldText m.id }
        else available
      match listModelsTable shown search with
      | some t => IO.println t
      | none => IO.println s!"No models matching \"{search.getD ""}\""
      return (0 : UInt32)
    let mut model : Option Model := none
    let mut suffixLevel : Option String := none
    if let some text := cli.model then
      let (m, level) ← resolveCliModel cli text models usable
      model := some m
      suffixLevel := level
    let auth ← match cli.apiKey with
      | some k => match model with
        | some m => pure { auth0 with runtime := [(m.provider, k)] }
        | none => throw <| IO.userError "--api-key requires a model to be specified via --model, --provider/--model, or --models"
      | none => pure auth0
    let usable (p : String) : Bool := usable p || auth.runtime.any (·.1 == p)
    -- The session file.
    let sessionDir ← match cli.sessionDir <|> (← IO.getEnv "LEAN_AGENT_SESSION_DIR").filter (!·.isEmpty) <|>
        settings.string? "sessionDir" with
      | some d => pure (some (← expandHome d))
      | none => pure none
    let mgr ← if cli.noSession then SessionManager.create cwd sessionDir false
      else if let some arg := cli.fork then
        match ← resolveSessionArg arg cwd sessionDir with
        | some (path, _) => SessionManager.forkFrom path cwd sessionDir
        | none => throw <| IO.userError s!"No session found matching '{arg}'"
      else if let some arg := cli.session then
        match ← resolveSessionArg arg cwd sessionDir with
        | some (path, true) => SessionManager.open path sessionDir
        | some (path, false) =>
          let other := ((← sessionInfo path).map (·.cwd)).getD "?"
          IO.println (yellowText s!"Session found in different project: {fieldText other}")
          if stdinTty && (← askYesNo "Fork this session into current directory?") then SessionManager.forkFrom path cwd sessionDir
          else IO.println "\x1b[2mAborted.\x1b[22m"; return (0 : UInt32)
        | none => throw <| IO.userError s!"No session found matching '{arg}'"
      else if cli.continueRecent then SessionManager.continueRecent cwd sessionDir
      else SessionManager.create cwd sessionDir
    if let some n := cli.name then
      let n := n.trimAscii.toString
      if n.isEmpty then throw <| IO.userError "--name requires a non-empty value"
      discard <| mgr.appendSessionInfo n
    -- Restore the model and thinking level of an existing session (pi's sdk.ts).
    let st ← mgr.get
    let hasExisting := !(st.contextMessages.filter (·.role != "system")).isEmpty
    let (savedModel, savedThinking) := st.selection
    let hasThinkingEntry := st.branch.any (·.type == "thinking_level_change")
    let mut fallback : Option String := none
    if model.isNone && hasExisting then
      if let some (p, id) := savedModel then
        match models.find? (fun m => m.provider == p && m.id == id) with
        | some m => if usable p then model := some m else fallback := some s!"Could not restore model {p}/{id}"
        | none => fallback := some s!"Could not restore model {p}/{id}"
    if model.isNone then
      model := findInitialModel models usable settings
      if let (some f, some m) := (fallback, model) then fallback := some s!"{f}. Using {m.provider}/{m.id}"
    if let some m := cli.baseUrl then model := model.map ({ · with baseUrl := m })
    -- `--base-url` is the endpoint of the selected model's provider for the whole session, so
    -- that `/model`, `/resume`, and `/fork` keep it when they pick another of its models.
    let models := match cli.baseUrl, model with
      | some url, some m => models.map fun x => if x.provider == m.provider then { x with baseUrl := url } else x
      | _, _ => models
    let defaultThinking := (settings.string? "defaultThinkingLevel").getD "medium"
    let perModel := model.bind fun m =>
      (settings.path? ["modelThinkingLevels", s!"{m.provider}/{m.id}"]).bind (·.getStr?.toOption)
    let requested := (cli.thinking <|> suffixLevel).getD <|
      if hasExisting then (if hasThinkingEntry then savedThinking.getD defaultThinking else defaultThinking)
      else perModel.getD defaultThinking
    let thinking := match model with | some m => m.clampThinkingLevel requested | none => "off"
    -- Tools, prompt, and resources.
    let toolNames := cli.tools.getD defaultToolNames
    let (systemFile, appendFiles) ← loadPromptFiles
    -- Only the global settings can let credentials through to tools (SECURITY.md).
    let credentials := CredentialPolicy.ofGlobalSettings globalSettings
    let protectedPaths ← if credentials.allowRead then pure [] else credentialPaths
    let contextFiles ← if cli.contextFiles then
        loadProjectContextFiles cwd protectedPaths fun path =>
          warn s!"context file {path} is not loaded: it may hold credentials"
      else pure #[]
    let (skills, skillWarnings) ← loadSkills cwd settings trusted cli.skills cli.noSkills
    for w in skillWarnings do warn s!"skill {w}"
    let templates ← loadPromptTemplates cwd settings trusted cli.templates cli.noTemplates
    let bashEnv : Array (String × Option String) := #[("LEAN_AGENT_PROVIDER", model.map (·.provider)),
      ("LEAN_AGENT_MODEL", model.map (·.id)), ("LEAN_AGENT_REASONING_LEVEL", some thinking), ("LEAN_AGENT_SESSION_ID", some st.id),
      ("LEAN_AGENT_SESSION_FILE", if st.persist then st.file else none)]
    let builtin ← builtinTools cwd allToolNames bashEnv credentials offline
    let cfg : SessionConfig := {
      cwd, settings, toolNames, contextFiles, skills, templates, sessionDir
      mode := if mode == "tui" then "interactive" else mode
      customPrompt := cli.systemPrompt <|> systemFile
      appendPrompt := appendFiles ++ cli.appendSystemPrompt
      env := ← providerEnv
      persist := !cli.noSession
      streamOptions := { maxTokens := cli.maxTokens, region := cli.region, profile := cli.profile }
      credentials }
    let s ← AgentSession.create cfg models auth model thinking mgr builtin toolNames
    s?.set (some s)
    -- New sessions record their model and thinking level; restored ones record changes.
    if let some m := model then
      if !hasExisting || savedModel != some (m.provider, m.id) then discard <| mgr.appendModelChange m.provider m.id
    if !hasExisting || savedThinking != some thinking then discard <| mgr.appendThinkingLevel thinking
    if let some f := fallback then warn f
    -- Extensions.
    let extPaths ← discoverExtensions cli.extensions cwd settings trusted cli.noExtensions
    let onError (msg : String) : IO Unit := do
      if (← s.listeners.get).isEmpty then IO.eprintln s!"\x1b[31m{plainText msg}\x1b[39m" else s.emit (.notify msg "error")
    s.startExtensions extPaths (mode == "tui" || mode == "rpc") (obj cli.flags) onError
    unless cli.flags.isEmpty do
      let mut registered : Array String := #[]
      for e in (← s.extensions.get).extensions do registered := registered ++ (← e.flags.get).map (·.1)
      let unknown := cli.flags.filter (!registered.contains ·.1) |>.map (s!"--{·.1}")
      unless unknown.isEmpty do
        throw <| IO.userError s!"Unknown option{if unknown.length > 1 then "s" else ""}: {", ".intercalate unknown}"
    (← s.extensions.get).notify (obj [("type", toJson "session_start"), ("reason", toJson "startup")])
    if mode != "tui" && model.isNone then throw <| IO.userError noModelsMessage
    -- Unlike pi, the background refresh is opt-in (`refreshModelCatalog` in the global settings).
    if backgroundCatalogRefresh globalSettings offline mode then
      discard <| IO.asTask (do try discard refreshCatalog catch _ => pure ())
    let mut messages := cli.messages
    -- As pi: piped stdin is prepended to the first message, with no separator.
    if !stdinTty && mode != "rpc" then
      let piped := (← readAll (← IO.getStdin)).trimAscii.toString
      unless piped.isEmpty do
        messages := if messages.isEmpty then #[piped] else messages.set! 0 (piped ++ messages[0]!)
    let stdout ← IO.getStdout
    let code ← match mode with
      | "rpc" => runRpc s; pure (0 : UInt32)
      | "json" =>
        stdout.putStrLn st.header.compress
        s.subscribe fun e => do
          if let some j := sessionEventJson e then stdout.putStrLn j.compress; stdout.flush
        for m in messages do s.prompt m (source := "print")
        pure (0 : UInt32)
      | "print" =>
        if messages.isEmpty then
          throw <| IO.userError "No message given. Pass a message, pipe one on stdin, or run interactively."
        for m in messages do s.prompt m (source := "print")
        printResult (← s.context.get).messages stdoutTty
      | _ =>
        let names := (← s.extensions.get).extensions.map fun e => ((e.path.splitOn "/").getLast?.getD e.path)
        runTui s messages names cli.resume
        pure (0 : UInt32)
    s.shutdown
    return code
  catch e =>
    if let some s ← s?.get then try s.shutdown catch _ => pure ()
    IO.eprintln s!"\x1b[31mError: {plainText (toString e)}\x1b[39m"
    return (1 : UInt32)
