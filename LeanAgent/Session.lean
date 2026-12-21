-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Settings
import LeanAgent.Tools

/-! Sessions, ported from pi (`packages/coding-agent/src/core/session-manager.ts` and
`messages.ts`), MIT; see THIRD-PARTY-LICENSES. Files use pi's format (version 3) and locations, so
pi and lean-agent can resume each other's sessions:
`<agentDir>/sessions/--<cwd>--/<timestamp>_<uuidv7>.jsonl`, a header line followed by tree entries
linked by `parentId`. Entries are kept as JSON, so unknown types survive a round trip. Migration
from versions 1 and 2 is not ported. -/
namespace LeanAgent
open Lean

def sessionVersion : Nat := 3

/-! ## Time and ids -/

/-- `new Date().toISOString()`: `2026-11-16T10:13:05.123Z`. -/
def isoTimestamp : IO String := do
  let now := Std.Time.DateTime.ofTimestamp (← Std.Time.Timestamp.now) .UTC
  return now.format "uuuu-MM-dd'T'HH:mm:ss.SSS'Z'"

/-- Milliseconds since the epoch for an ISO-8601 UTC timestamp, or 0. -/
def parseIsoTimestamp (s : String) : Nat :=
  match s.splitOn "T" with
  | [date, time] =>
    match (date.splitOn "-").map String.toNat?, (time.dropEndWhile (· == 'Z')).toString.splitOn ":" with
    | [some y, some mo, some d], [h, mi, sec] =>
      let secParts := sec.splitOn "."
      let s := (secParts[0]!.toNat?).getD 0
      let ms := ((secParts[1]?.bind fun f => ((f.take 3).toString ++ String.ofList (List.replicate (3 - min 3 f.length) '0')).toNat?)).getD 0
      let (yy, mm) := if mo ≤ 2 then (y - 1, mo + 9) else (y, mo - 3)
      let era := yy / 400
      let yoe := yy - era * 400
      let doe := yoe * 365 + yoe / 4 - yoe / 100 + (153 * mm + 2) / 5 + d - 1
      let days := era * 146097 + doe - 719468
      (days * 86400 + h.toNat?.getD 0 * 3600 + mi.toNat?.getD 0 * 60 + s) * 1000 + ms
    | _, _ => 0
  | _ => 0

private def hex (n bits : Nat) : String :=
  let digits := (bits + 3) / 4
  let raw := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (digits - min digits raw.length) '0') ++ raw

private def randomBits (bits : Nat) : IO Nat := do
  let mut n := 0
  for _ in [:bits / 16 + 1] do
    n := n * 65536 + (← IO.rand 0 65535)
  return n % (2 ^ bits)

/-- An RFC 9562 version-7 UUID. -/
def uuidv7 : IO String := do
  let ms := (← nowMs) % (2 ^ 48)
  let randA ← randomBits 12
  let randB ← randomBits 62
  let ts := hex ms 48
  let b := hex randB 62 |>.toList
  let variant := (8 + randB / (2 ^ 60)) % 16
  let tail := String.ofList (hex (randB % (2 ^ 60)) 60).toList
  let _ := b
  return s!"{ts.take 8}-{ts.drop 8}-7{hex randA 12}-{hex variant 4}{tail.take 3}-{tail.drop 3}"

/-! ## Messages from JSON -/

def Content.ofJson? (j : Json) : Option Content :=
  match str j "type" with
  | "text" => some (.text (str j "text"))
  | "thinking" => some (.thinking (str j "thinking") (str j "thinkingSignature") ((j.getObjValAs? Bool "redacted").toOption.getD false))
  | "image" => some (.image (str j "data") (str j "mimeType"))
  | "toolCall" => some (.toolCall (str j "id") (str j "name") ((field? j "arguments").getD (obj []))
      (j.getObjValAs? String "argumentsError").toOption)
  | _ => none

private def contentOf (j : Json) : Array Content :=
  match field? j "content" with
  | some (.str s) => #[.text s]
  | some (.arr xs) => xs.filterMap Content.ofJson?
  | _ => #[]

def Usage.ofJson (u : Json) : Usage :=
  let n (k : String) := (u.getObjValAs? Nat k).toOption.getD 0
  let c := (field? u "cost").getD (obj [])
  let f (k : String) := match field? c k with | some (.num x) => x.toFloat | _ => 0
  { input := n "input", output := n "output", cacheRead := n "cacheRead", cacheWrite := n "cacheWrite",
    cacheWrite1h := n "cacheWrite1h", reasoning := (u.getObjValAs? Nat "reasoning").toOption, totalTokens := n "totalTokens",
    cost := { input := f "input", output := f "output", cacheRead := f "cacheRead", cacheWrite := f "cacheWrite", total := f "total" } }

def StopReason.ofString : String → StopReason
  | "stop" => .stop | "length" => .length | "toolUse" => .toolUse | "error" => .error | "aborted" => .aborted | _ => .pending

/-- `Ran \`cmd\`` text for a `bashExecution` message (pi's `bashExecutionToText`). -/
def bashExecutionText (j : Json) : String := Id.run do
  let output := str j "output"
  let mut text := s!"Ran `{str j "command"}`\n" ++ (if output.isEmpty then "(no output)" else s!"```\n{output}\n```")
  if (j.getObjValAs? Bool "cancelled").toOption.getD false then text := text ++ "\n\n(command cancelled)"
  else if let some code := (j.getObjValAs? Int "exitCode").toOption then
    if code != 0 then text := text ++ s!"\n\nCommand exited with code {code}"
  if (j.getObjValAs? Bool "truncated").toOption.getD false then
    if let some p := (j.getObjValAs? String "fullOutputPath").toOption then
      text := text ++ s!"\n\n[Output truncated. Full output: {p}]"
  return text

/-- pi's prompt section order (`buildSystemPromptSections`), which `systemPromptParts` follows. -/
def promptSectionOrder : List String :=
  ["preamble", "tools", "rules", "docs", "addendum", "project_context", "skills", "cwd"]

/-- A system message's `sections` object in order. `Json` objects are ordered by key, so lean-agent
also writes the order as `sectionOrder`; names listed there come first, then names in pi's prompt
order (for files written by pi or by older lean-agent), then the rest by name. -/
def orderSections (order : List String) (kvs : Std.TreeMap.Raw String Json) : Array (String × Option String) :=
  let named := (order ++ promptSectionOrder).eraseDups
  let first := named.filterMap fun n => (kvs.get? n).map fun v => (n, v.getStr?.toOption)
  let rest := kvs.toList.filterMap fun (k, v) => if named.contains k then none else some (k, v.getStr?.toOption)
  (first ++ rest).toArray

/-- A persisted message as a model-facing message (custom roles become user text, as pi's `convertToLlm`). -/
def Message.ofJson? (j : Json) : Option Message :=
  let ts := (j.getObjValAs? Nat "timestamp").toOption.getD 0
  match str j "role" with
  | "system" =>
    let content := match field? j "content" with
      | some (.str s) => s
      | _ => contentText (contentOf j)
    let toolsAdded := ((j.getObjValAs? (Array Json) "toolsAdded").toOption.getD #[]).filterMap fun t =>
      (t.getObjValAs? String "name").toOption.map fun name =>
        ({ name, description := str t "description", parameters := (field? t "parameters").getD (obj []) } : Tool)
    let toolsRemoved := ((j.getObjValAs? (Array Json) "toolsRemoved").toOption.getD #[]).map (str · "name")
    let sections : Array (String × Option String) := match field? j "sections" with
      | some (.obj kvs) =>
        orderSections ((j.getObjValAs? (Array String) "sectionOrder").toOption.getD #[]).toList kvs
      | _ => #[]
    some (.system { content, sections, toolsAdded, toolsRemoved, timestamp := ts })
  | "user" => some (.user (contentOf j) ts)
  | "assistant" =>
    let a : AssistantMessage := {
      content := contentOf j, api := str j "api", provider := str j "provider", model := str j "model"
      usage := ((field? j "usage").map Usage.ofJson).getD {}, stopReason := .ofString (str j "stopReason")
      errorMessage := (j.getObjValAs? String "errorMessage").toOption
      rawStopReason := (j.getObjValAs? String "rawStopReason").toOption
      thinkingLevel := (j.getObjValAs? String "thinkingLevel").toOption, timestamp := ts }
    some (.assistant a)
  | "toolResult" =>
    let r : ToolResultMessage := {
      toolCallId := str j "toolCallId", toolName := str j "toolName", content := contentOf j
      details := (field? j "details").getD (obj []), isError := (j.getObjValAs? Bool "isError").toOption.getD false
      durationMs := (j.getObjValAs? Nat "durationMs").toOption, timestamp := ts }
    some (.toolResult r)
  | "bashExecution" =>
    if (j.getObjValAs? Bool "excludeFromContext").toOption.getD false then none
    else some (.user #[.text (bashExecutionText j)] ts)
  | "custom" => some (.user (contentOf j) ts)
  | _ => none

def compactionSummaryPrefix := "The conversation history before this point was compacted into the following summary:\n\n<summary>\n"
def compactionSummarySuffix := "\n</summary>"
def branchSummaryPrefix := "The following is a summary of a branch that this conversation came back from:\n\n<summary>\n"
def branchSummarySuffix := "</summary>"

/-! ## Entries -/

structure Entry where
  json : Json
  deriving Inhabited

def Entry.type (e : Entry) : String := str e.json "type"
def Entry.id (e : Entry) : String := str e.json "id"
def Entry.parentId (e : Entry) : Option String := (e.json.getObjValAs? String "parentId").toOption
def Entry.timestamp (e : Entry) : String := str e.json "timestamp"
def Entry.message? (e : Entry) : Option Json := if e.type == "message" then field? e.json "message" else none

/-- The model messages an entry contributes (pi's `sessionEntryToContextMessages` and `convertToLlm`). -/
def Entry.contextMessages (e : Entry) : Array Message :=
  let ts := parseIsoTimestamp e.timestamp
  match e.type with
  | "message" => ((e.message?.bind Message.ofJson?).toList).toArray
  | "custom_message" => #[.user (contentOf e.json) ts]
  | "branch_summary" =>
    let s := str e.json "summary"
    if s.isEmpty then #[] else #[.user #[.text (branchSummaryPrefix ++ s ++ branchSummarySuffix)] ts]
  | "compaction" =>
    let summary := Message.user #[.text (compactionSummaryPrefix ++ str e.json "summary" ++ compactionSummarySuffix)] ts
    match (field? e.json "systemMessage").bind Message.ofJson? with
    | some sys => #[sys, summary]
    | none => #[summary]
  | _ => #[]

/-- Messages edited by later `context_edit` entries: `null` omits, `content` replaces. -/
private def applyEdit (edit : Json) (msgs : Array Message) : Array Message :=
  match field? edit "replacement" with
  | none | some .null => #[]
  | some r =>
    let content := match field? r "content" with
      | some (.str s) => #[Content.text s]
      | some (.arr xs) => xs.filterMap Content.ofJson?
      | _ => #[]
    msgs.map fun
      | .user _ ts => .user content ts
      | .assistant a => .assistant { a with content }
      | .toolResult t => .toolResult { t with content }
      | m => m

/-! ## The session manager -/

structure SessionState where
  header : Json
  entries : Array Entry := #[]
  /-- `none` before any entry; set to each appended entry. -/
  leaf : Option String := none
  file : Option String := none
  persist : Bool := true
  flushed : Bool := false
  cwd : String
  sessionDir : String

abbrev SessionManager := IO.Ref SessionState

def SessionState.id (s : SessionState) : String := str s.header "id"

def sessionsRoot : IO String := return s!"{← agentDir}/sessions"

/-- pi's per-cwd directory name: `/Users/a/proj` becomes `--Users-a-proj--`. -/
def encodeCwd (cwd : String) : String :=
  let trimmed := if cwd.startsWith "/" || cwd.startsWith "\\" then (cwd.drop 1).toString else cwd
  "--" ++ trimmed.map (fun c => if c == '/' || c == '\\' || c == ':' then '-' else c) ++ "--"

def defaultSessionDir (cwd : String) : IO String := return s!"{← sessionsRoot}/{encodeCwd cwd}"

private def generateEntryId (s : SessionState) : IO String := do
  for _ in [:100] do
    let id := hex (← randomBits 32) 32
    unless s.entries.any (·.id == id) do return id
  uuidv7

private def hasConversation (s : SessionState) : Bool :=
  s.entries.any fun e => match e.message? with
    | some m => str m "role" == "user" || str m "role" == "assistant"
    | none => false

private def writeAll (path : String) (s : SessionState) : IO Unit := do
  if let some parent := (System.FilePath.mk path).parent then IO.FS.createDirAll parent
  IO.FS.writeFile path (String.join ((#[s.header] ++ s.entries.map (·.json)).toList.map (·.compress ++ "\n")))

/-- Write lazily: nothing reaches disk until the session has a user or assistant message. -/
private def persistEntry (mgr : SessionManager) (e : Entry) : IO Unit := do
  let s ← mgr.get
  let some path := s.file | return
  unless s.persist do return
  if !s.flushed then
    if hasConversation s then
      writeAll path s
      mgr.modify ({ · with flushed := true })
  else
    let h ← IO.FS.Handle.mk path .append
    h.putStr (e.json.compress ++ "\n")
    h.flush

/-- Append an entry as a child of the leaf, which it becomes. -/
def SessionManager.append (mgr : SessionManager) (type : String) (fields : List (String × Json)) : IO Entry := do
  let s ← mgr.get
  let id ← generateEntryId s
  let parent : Json := match s.leaf with | some p => toJson p | none => .null
  let e : Entry := { json := obj <| [("type", toJson type), ("id", toJson id), ("parentId", parent),
    ("timestamp", toJson (← isoTimestamp))] ++ fields }
  mgr.modify fun s => { s with entries := s.entries.push e, leaf := some id }
  persistEntry mgr e
  return e

def SessionManager.appendMessage (mgr : SessionManager) (m : Message) : IO Entry :=
  mgr.append "message" [("message", toJson m)]

def SessionManager.appendModelChange (mgr : SessionManager) (provider modelId : String) : IO Entry :=
  mgr.append "model_change" [("provider", toJson provider), ("modelId", toJson modelId)]

def SessionManager.appendThinkingLevel (mgr : SessionManager) (level : String) : IO Entry :=
  mgr.append "thinking_level_change" [("thinkingLevel", toJson level)]

def SessionManager.appendSessionInfo (mgr : SessionManager) (name : String) : IO Entry :=
  mgr.append "session_info" [("name", toJson ((name.replace "\r" " ").replace "\n" " ").trimAscii.toString)]

def SessionManager.appendCustom (mgr : SessionManager) (customType : String) (data : Json) : IO Entry :=
  mgr.append "custom" [("customType", toJson customType), ("data", data)]

def SessionManager.appendCustomMessage (mgr : SessionManager) (customType : String) (content : Array Content)
    (display : Bool) : IO Entry :=
  mgr.append "custom_message" [("customType", toJson customType), ("content", toJson content), ("display", toJson display)]

/-- Root-first entries from the root to `fromId` (default the leaf). -/
def SessionState.branch (s : SessionState) (fromId : Option String := none) : Array Entry := Id.run do
  let start := fromId <|> s.leaf
  let some id := start | return #[]
  let mut path := #[]
  let mut cur := s.entries.find? (·.id == id)
  let mut guard := s.entries.size + 1
  while guard > 0 do
    guard := guard - 1
    let some e := cur | break
    path := path.push e
    cur := e.parentId.bind fun p => if p == e.id then none else s.entries.find? (·.id == p)
  return path.reverse

/-- Entries in context: the latest compaction, its kept entries (minus pre-cut system messages),
then everything after it (pi's `buildContextEntries`). -/
def contextEntries (path : Array Entry) : Array Entry := Id.run do
  let some idx := (path.zipIdx.toList.reverse.find? (·.1.type == "compaction")).map (·.2) | return path
  let compaction := path[idx]!
  let firstKept := str compaction.json "firstKeptEntryId"
  let mut out := #[compaction]
  let mut found := false
  for e in path.extract 0 idx do
    if e.id == firstKept then found := true
    if found && !(e.message?.any (str · "role" == "system")) then out := out.push e
  return out ++ path.extract (idx + 1) path.size

/-- Context entries with their model messages, after context edits. -/
def projectEntries (path : Array Entry) : Array (Entry × Array Message) :=
  let entries := contextEntries path
  let edits := entries.filter (·.type == "context_edit")
  entries.zipIdx.map fun (e, i) =>
    let msgs := if e.type == "compaction" && i > 0 then #[] else e.contextMessages
    match edits.toList.reverse.find? (str ·.json "targetId" == e.id) with
    | some edit => (e, applyEdit edit.json msgs)
    | none => (e, msgs)

def SessionState.contextMessages (s : SessionState) : Array Message :=
  (projectEntries (s.branch)).flatMap (·.2)

/-- The model and thinking level recorded on the active branch (pi's `getSessionContextSettings`). -/
def SessionState.selection (s : SessionState) : Option (String × String) × Option String := Id.run do
  let mut model := none
  let mut thinking := none
  for e in s.branch do
    match e.type with
    | "thinking_level_change" => thinking := some (str e.json "thinkingLevel")
    | "model_change" => model := some (str e.json "provider", str e.json "modelId")
    | "message" =>
      if let some m := e.message? then
        if str m "role" == "assistant" then model := some (str m "provider", str m "model")
    | _ => pure ()
  return (model, thinking)

/-- The session's display name: the last `session_info` in the file. -/
def SessionState.name (s : SessionState) : Option String :=
  (s.entries.toList.reverse.find? (·.type == "session_info")).bind fun e =>
    let n := str e.json "name" |>.trimAscii.toString
    if n.isEmpty then none else some n

/-! ## Opening and listing -/

private def newHeader (cwd : String) (parent : Option String := none) : IO Json := do
  return obj <| [("type", toJson "session"), ("version", toJson sessionVersion), ("id", toJson (← uuidv7)),
    ("timestamp", toJson (← isoTimestamp)), ("cwd", toJson cwd)] ++ opt "parentSession" parent

private def fileNameFor (header : Json) : String :=
  s!"{(str header "timestamp").map (fun c => if c == ':' || c == '.' then '-' else c)}_{str header "id"}.jsonl"

/-- A new session in `sessionDir` (default: the cwd's directory). -/
def SessionManager.create (cwd : String) (sessionDir : Option String := none) (persist := true) : IO SessionManager := do
  let dir ← match sessionDir with | some d => pure d | none => defaultSessionDir cwd
  let header ← newHeader cwd
  IO.mkRef { header, cwd, sessionDir := dir, persist, file := if persist then some s!"{dir}/{fileNameFor header}" else none }

def readEntries (path : String) : IO (Option (Json × Array Entry)) := do
  let text ← IO.FS.readFile path
  let parsed := (text.splitOn "\n").filterMap fun line =>
    if line.trimAscii.isEmpty then none else (Json.parse line).toOption
  return match parsed with
    | header :: rest =>
      if str header "type" == "session" && (header.getObjValAs? String "id").isOk then
        some (header, rest.toArray.map fun j => ({ json := j } : Entry))
      else none
    | [] => none

/-- Open a session file; the leaf is its last entry. -/
def SessionManager.open (path : String) (sessionDir : Option String := none) (cwdOverride : Option String := none) :
    IO SessionManager := do
  let some (header, entries) ← readEntries path | throw <| IO.userError s!"Session file is not a valid lean-agent session: {path}"
  let cwd := cwdOverride.getD (str header "cwd")
  let dir := sessionDir.getD (((System.FilePath.mk path).parent.map toString).getD ".")
  IO.mkRef { header, entries, leaf := entries.back?.map (·.id), file := some path, flushed := true, cwd, sessionDir := dir }

structure SessionInfo where
  path : String
  id : String
  cwd : String
  name : Option String
  modified : Nat
  messageCount : Nat
  firstMessage : String
  deriving Inhabited

/-- pi's `buildSessionInfo`. -/
def sessionInfo (path : String) : IO (Option SessionInfo) := do
  try
    let some (header, entries) ← readEntries path | return none
    let mut name := none
    let mut count := 0
    let mut first := ""
    let mut last := 0
    for e in entries do
      if e.type == "session_info" then
        let n := (str e.json "name").trimAscii.toString
        name := if n.isEmpty then none else some n
      if let some m := e.message? then
        count := count + 1
        let role := str m "role"
        if role == "user" || role == "assistant" then
          let ts := (m.getObjValAs? Nat "timestamp").toOption.getD (parseIsoTimestamp e.timestamp)
          last := max last ts
          let text := match field? m "content" with
            | some (.str s) => s
            | _ => " ".intercalate ((contentOf m).filterMap fun | .text t => some t | _ => none).toList
          if role == "user" && first.isEmpty && !text.isEmpty then first := text
    let modified := if last > 0 then last else parseIsoTimestamp (str header "timestamp")
    return some { path, id := str header "id", cwd := str header "cwd", name, modified, messageCount := count,
                  firstMessage := if first.isEmpty then "(no messages)" else first }
  catch _ => return none

def sessionFilesIn (dir : String) : IO (Array String) := do
  unless ← System.FilePath.isDir dir do return #[]
  return ((← System.FilePath.readDir dir).filter (·.fileName.endsWith ".jsonl")).map (·.path.toString)

/-- The sessions that belong to `cwd`: with a cwd, those whose header `cwd` is that directory
(different cwds can share a session directory, see `encodeCwd`); without one, all of them. -/
def selectSessions (cwd : Option String) (infos : Array SessionInfo) : Array SessionInfo :=
  match cwd with
  | some c => infos.filter (·.cwd == c)
  | none => infos

/-- Sessions for a cwd (or every cwd), most recent first. -/
def listSessions (cwd : Option String := none) (sessionDir : Option String := none) : IO (Array SessionInfo) := do
  let dirs ← match sessionDir, cwd with
    | some d, _ => pure #[d]
    | none, some c => pure #[← defaultSessionDir c]
    | none, none =>
      let root ← sessionsRoot
      if ← System.FilePath.isDir root then
        pure ((← System.FilePath.readDir root).map (·.path.toString))
      else pure #[]
  let mut infos := #[]
  for d in dirs do
    for f in ← sessionFilesIn d do
      if let some i ← sessionInfo f then infos := infos.push i
  return (selectSessions cwd infos).qsort (fun a b => a.modified > b.modified)

/-- The most recent session for `cwd`, or a new one (pi's `continueRecent`). -/
def SessionManager.continueRecent (cwd : String) (sessionDir : Option String := none) : IO SessionManager := do
  match (← listSessions (some cwd) sessionDir)[0]? with
  | some info => SessionManager.open info.path sessionDir cwd
  | none => SessionManager.create cwd sessionDir

/-- A `path|id` argument: a path, or a full or partial id here, else anywhere (pi's resolution order). -/
def resolveSessionArg (arg cwd : String) (sessionDir : Option String := none) : IO (Option (String × Bool)) := do
  if arg.contains '/' || arg.endsWith ".jsonl" then
    return some (if arg.startsWith "/" then arg else s!"{cwd}/{arg}", true)
  let local_ ← listSessions (some cwd) sessionDir
  if let some i := local_.find? (·.id == arg) <|> local_.find? (·.id.startsWith arg) then return some (i.path, true)
  let all ← listSessions none sessionDir
  if let some i := all.find? (·.id == arg) <|> all.find? (·.id.startsWith arg) then return some (i.path, false)
  return none

/-- Copy a session into the cwd as a new session with a fresh id (pi's `forkFrom`). -/
def SessionManager.forkFrom (source cwd : String) (sessionDir : Option String := none) : IO SessionManager := do
  let some (_, entries) ← readEntries source | throw <| IO.userError s!"Cannot fork: source session file is empty or invalid: {source}"
  let dir ← match sessionDir with | some d => pure d | none => defaultSessionDir cwd
  let header ← newHeader cwd (some source)
  let path := s!"{dir}/{fileNameFor header}"
  let s : SessionState := { header, entries, leaf := entries.back?.map (·.id), file := some path, flushed := true, cwd, sessionDir := dir }
  writeAll path s
  IO.mkRef s

/-- A new session holding the path from the root to `leafId` (pi's `createBranchedSession`, without labels). -/
def SessionManager.branchedFrom (mgr : SessionManager) (leafId : Option String) : IO SessionManager := do
  let s ← mgr.get
  let path := match leafId with | some id => s.branch (some id) | none => #[]
  let kept := path.filter (·.type != "label")
  let rechained := kept.zipIdx.map fun (e, i) =>
    { json := e.json.setObjVal! "parentId" (if i == 0 then .null else toJson kept[i - 1]!.id) : Entry }
  let header ← newHeader s.cwd s.file
  let file := if s.persist then some s!"{s.sessionDir}/{fileNameFor header}" else none
  let state : SessionState := { header, entries := rechained, leaf := rechained.back?.map (·.id), persist := s.persist,
                                file, cwd := s.cwd, sessionDir := s.sessionDir }
  let state := { state with flushed := false }
  if state.persist && hasConversation state then
    if let some p := state.file then writeAll p state
    IO.mkRef { state with flushed := true }
  else IO.mkRef state

/-- `5m`, `3h`, `2d`, `1w`, `4mo`, `1y`, as pi's resume picker shows ages. -/
def formatAge (nowMs thenMs : Nat) : String :=
  let m := (nowMs - thenMs) / 60000
  if m < 1 then "now" else if m < 60 then s!"{m}m"
  else let h := m / 60
    if h < 24 then s!"{h}h" else let d := h / 24
      if d < 7 then s!"{d}d" else if d < 30 then s!"{d / 7}w" else if d < 365 then s!"{d / 30}mo" else s!"{d / 365}y"

end LeanAgent
