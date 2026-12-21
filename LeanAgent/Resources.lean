-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Settings

/-! Skills and prompt templates, ported from pi (`packages/coding-agent/src/core/skills.ts` and
`prompt-templates.ts`), MIT; see THIRD-PARTY-LICENSES. Project resources (`.lean-agent/skills`,
`.agents/skills`, `.lean-agent/prompts`) load only for trusted projects, as in pi. -/
namespace LeanAgent
open Lean

/-! ## Frontmatter -/

/-- Split `---` YAML frontmatter (a `key: value` subset) from the body. -/
def parseFrontmatter (text : String) : List (String × String) × String := Id.run do
  let text := (if text.startsWith "﻿" then (text.drop 1).toString else text).replace "\r\n" "\n"
  unless text.startsWith "---" do return ([], text)
  let rest := (text.drop 3).toString
  match rest.splitOn "\n---" with
  | yaml :: body :: more =>
    let fields := (yaml.splitOn "\n").filterMap fun line =>
      match line.splitOn ":" with
      | k :: vs@(_ :: _) =>
        let key := k.trimAscii.toString
        let v := (":".intercalate vs).trimAscii.toString
        let v := if v.length ≥ 2 && ((v.startsWith "\"" && v.endsWith "\"") || (v.startsWith "'" && v.endsWith "'"))
          then ((v.drop 1).dropEnd 1).toString else v
        if key.isEmpty || key.startsWith "#" then none else some (key, v)
      | _ => none
    let body := "\n---".intercalate (body :: more)
    let body := ((body.dropWhile (· != '\n')).drop 1).toString
    return (fields, body.trimAscii.toString)
  | _ => return ([], text)

/-! ## Skills -/

structure Skill where
  name : String
  description : String
  filePath : String
  baseDir : String
  disableModelInvocation : Bool := false
  deriving Inhabited

private def isMarkdown (p : String) : Bool := p.endsWith ".md"

private def parentDir (p : String) : String := ((System.FilePath.mk p).parent.map toString).getD "."

private def baseName (p : String) : String := ((p.splitOn "/").getLast?).getD p

def loadSkillFile (path : String) (requireDescription := true) : IO (Option Skill × List String) := do
  let (fields, _) := parseFrontmatter (← IO.FS.readFile path)
  let name := match fields.lookup "name" with
    | some n => if n.isEmpty then baseName (parentDir path) else n
    | none => if baseName path == "SKILL.md" then baseName (parentDir path) else (baseName path).dropEnd 3 |>.toString
  let description := (fields.lookup "description").getD ""
  let mut warnings := []
  if name.length > 64 then warnings := warnings ++ [s!"name exceeds 64 characters ({name.length})"]
  unless name.all (fun c => c.isLower || c.isDigit || c == '-') do
    warnings := warnings ++ ["name contains invalid characters (must be lowercase a-z, 0-9, hyphens only)"]
  if description.trimAscii.isEmpty then
    return (none, if requireDescription then warnings ++ ["description is required"] else warnings)
  if description.length > 1024 then warnings := warnings ++ [s!"description exceeds 1024 characters ({description.length})"]
  return (some { name, description, filePath := path, baseDir := parentDir path,
                 disableModelInvocation := fields.lookup "disable-model-invocation" == some "true" }, warnings)

/-- pi's directory scan: a `SKILL.md` ends the descent; loose `.md` files count only at the root of
`.lean-agent`-style dirs, or below the root of `.agents`-style dirs. -/
partial def scanSkillDir (dir : String) (agentsMode : Bool) (depth : Nat := 0) : IO (Array String) := do
  unless ← System.FilePath.isDir dir do return #[]
  if ← System.FilePath.pathExists s!"{dir}/SKILL.md" then return #[s!"{dir}/SKILL.md"]
  let entries := ((← System.FilePath.readDir dir).filter fun e =>
    !e.fileName.startsWith "." && e.fileName != "node_modules").qsort (·.fileName < ·.fileName)
  let mut out := #[]
  for e in entries do
    let p := e.path.toString
    if ← System.FilePath.isDir p then out := out ++ (← scanSkillDir p agentsMode (depth + 1))
    else if isMarkdown e.fileName && ((agentsMode && depth > 0) || (!agentsMode && depth == 0)) then out := out.push p
  return out

/-- Directories from `cwd` up to its git root (or `/`). -/
def ancestorsToGitRoot (cwd : String) : IO (List String) := do
  let parts := (cwd.splitOn "/").filter (!·.isEmpty)
  let mut out := []
  for n in (List.range (parts.length + 1)).reverse do
    let dir := "/" ++ "/".intercalate (parts.take n)
    out := out ++ [dir]
    if ← System.FilePath.pathExists s!"{dir}/.git" then break
  return out

/-- The project's `.agents/skills` directories: those of `cwd` and its ancestors up to the git
root (up to `/` outside a repository). The user's own `~/.agents/skills` is not one of them,
however `home` (`$HOME`) spells the home directory. -/
def projectAgentsSkillDirsFor (home : Option String) (cwd : String) : IO (List String) := do
  let home? ← (home.filter (!·.isEmpty)).mapM canonicalPath
  let dirs ← (← ancestorsToGitRoot cwd).filterM fun d => return some (← canonicalPath d) != home?
  return dirs.map (s!"{·}/.agents/skills")

def projectAgentsSkillDirs (cwd : String) : IO (List String) := do
  projectAgentsSkillDirsFor (← IO.getEnv "HOME") cwd

def loadSkills (cwd : String) (settings : Settings) (trusted : Bool) (cliPaths : List String := []) (noSkills := false) :
    IO (Array Skill × Array String) := do
  let agent ← agentDir
  let home := (← IO.getEnv "HOME").getD ""
  let mut candidates : Array (String × Bool) := #[]
  for p in cliPaths do candidates := candidates.push (p, false)
  unless noSkills do
    if trusted then
      if let some dir ← projectConfigDir cwd then candidates := candidates.push (s!"{dir}/skills", false)
      for d in ← projectAgentsSkillDirs cwd do candidates := candidates.push (d, true)
    for p in settings.strings "skills" do candidates := candidates.push (if p.startsWith "/" then p else s!"{agent}/{p}", false)
    candidates := candidates.push (s!"{agent}/skills", false)
    candidates := candidates.push (s!"{home}/.agents/skills", true)
  let mut skills : Array Skill := #[]
  let mut warnings : Array String := #[]
  for (p, agentsMode) in candidates do
    let files ← if isMarkdown p then pure #[p] else scanSkillDir p agentsMode
    for f in files do
      try
        let (skill, ws) ← loadSkillFile f (baseName f == "SKILL.md")
        for w in ws do warnings := warnings.push s!"{f}: {w}"
        if let some s := skill then
          if skills.any (·.name == s.name) then warnings := warnings.push s!"{f}: name \"{s.name}\" collision"
          else skills := skills.push s
      catch e => warnings := warnings.push s!"{f}: {e}"
  return (skills, warnings)

private def xmlEscape (s : String) : String :=
  s.foldl (init := "") fun acc c => acc ++ match c with
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | '\'' => "&apos;" | c => c.toString

/-- The `<skills>` system-prompt section body (pi's `formatSkillsForPrompt`), if any skill is listed. -/
def skillsPromptSection (skills : Array Skill) (tools : List String) : Option String :=
  let listed := skills.filter (!·.disableModelInvocation)
  if listed.isEmpty || !(tools.contains "read" || tools.contains "bash") then none else
  let how := if tools.contains "read" then "Use the read tool to load a skill's file when the task matches its description."
    else "Use bash to load a skill's file when the task matches its description."
  let entries := listed.toList.map fun s =>
    s!"  <skill>\n    <name>{xmlEscape s.name}</name>\n    <description>{xmlEscape s.description}</description>\n    <location>{xmlEscape s.filePath}</location>\n  </skill>"
  some s!"The following skills provide specialized instructions for specific tasks.\n{how}\nResolve relative paths against the skill's directory (parent of SKILL.md). Use absolute paths in tool calls.\n\n<available_skills>\n{"\n".intercalate entries}\n</available_skills>"

/-- `/skill:name args` becomes pi's `<skill>` block; unknown skills pass through. -/
def expandSkill (skills : Array Skill) (text : String) : IO String := do
  unless text.startsWith "/skill:" do return text
  let rest := (text.drop 7).toString
  let (name, args) := match rest.splitOn " " with
    | n :: more => (n, (" ".intercalate more).trimAscii.toString)
    | [] => (rest, "")
  let some s := skills.find? (·.name == name) | return text
  let (_, body) := parseFrontmatter (← IO.FS.readFile s.filePath)
  let block := s!"<skill name=\"{s.name}\" location=\"{s.filePath}\">\nReferences are relative to {s.baseDir}.\n\n{body}\n</skill>"
  return if args.isEmpty then block else s!"{block}\n\n{args}"

/-! ## Prompt templates -/

structure PromptTemplate where
  name : String
  description : String
  argumentHint : Option String := none
  content : String
  path : String
  deriving Inhabited

def loadPromptTemplate (path : String) : IO PromptTemplate := do
  let raw ← IO.FS.readFile path
  let (fields, body) := parseFrontmatter raw
  let content := if fields.isEmpty && !raw.startsWith "---" then raw.replace "\r\n" "\n" else body
  let firstLine := ((content.splitOn "\n").find? (!·.trimAscii.isEmpty)).getD ""
  let fallback := if firstLine.length > 60 then (firstLine.take 60).toString ++ "..." else firstLine
  return { name := ((baseName path).dropEnd 3).toString, description := (fields.lookup "description").getD fallback,
           argumentHint := fields.lookup "argument-hint", content, path }

def loadPromptTemplates (cwd : String) (settings : Settings) (trusted : Bool) (cliPaths : List String := [])
    (noTemplates := false) : IO (Array PromptTemplate) := do
  let agent ← agentDir
  let mut dirs := cliPaths.toArray
  unless noTemplates do
    if trusted then
      if let some dir ← projectConfigDir cwd then dirs := dirs.push s!"{dir}/prompts"
    dirs := dirs ++ ((settings.strings "prompts").map fun p => if p.startsWith "/" then p else s!"{agent}/{p}").toArray
    dirs := dirs.push s!"{agent}/prompts"
  let mut out : Array PromptTemplate := #[]
  for d in dirs do
    let files ← if isMarkdown d then pure (if ← System.FilePath.pathExists d then #[d] else #[])
      else if ← System.FilePath.isDir d then
        pure (((← System.FilePath.readDir d).filter fun e => isMarkdown e.fileName && !e.fileName.startsWith ".").map
          (·.path.toString) |>.qsort (· < ·))
      else pure #[]
    for f in files do
      try
        let t ← loadPromptTemplate f
        unless out.any (·.name == t.name) do out := out.push t
      catch _ => pure ()
  return out

/-- pi's `parseCommandArgs`: whitespace-separated, with quotes opening only at a token's start. -/
def parseCommandArgs (s : String) : List String := Id.run do
  let cs := s.toList.toArray
  let mut args : List String := []
  let mut i := 0
  while i < cs.size do
    if cs[i]!.isWhitespace then i := i + 1; continue
    let q := cs[i]!
    if (q == '"' || q == '\'') then
      -- Find the closing quote; an unclosed quote is literal.
      let mut j := i + 1
      let mut tok := ""
      let mut closed := false
      while j < cs.size do
        if cs[j]! == '\\' && j + 1 < cs.size && cs[j+1]! == q then tok := tok.push q; j := j + 2; continue
        if cs[j]! == q then closed := true; break
        tok := tok.push cs[j]!
        j := j + 1
      if closed then
        args := args ++ [tok]
        i := j + 1
        continue
    let mut tok := ""
    while i < cs.size && !cs[i]!.isWhitespace do
      tok := tok.push cs[i]!
      i := i + 1
    args := args ++ [tok]
  return args

/-- pi's `substituteArgs`: `$N`, `$@`, `$ARGUMENTS`, `${N:-default}`, `${@:-default}`, `${@:N}`, `${@:N:L}`. -/
def substituteArgs (content : String) (args : List String) : String := Id.run do
  let arg (n : Nat) := if n == 0 then "" else (args[n - 1]?).getD ""
  let all := " ".intercalate args
  let cs := content.toList.toArray
  let mut out := ""
  let mut i := 0
  let readNum (j : Nat) : Nat × Nat := Id.run do
    let mut k := j
    let mut n := 0
    while k < cs.size && cs[k]!.isDigit do
      n := n * 10 + (cs[k]!.toNat - '0'.toNat)
      k := k + 1
    return (n, k)
  while i < cs.size do
    let c := cs[i]!
    if c == '$' && i + 1 < cs.size then
      let n := cs[i+1]!
      if n == '{' then
        let close := (List.range (cs.size - i)).find? (fun d => cs[i + d]! == '}')
        if let some d := close then
          let inner := String.ofList (cs.extract (i + 2) (i + d)).toList
          let replaced : Option String :=
            match inner.splitOn ":-" with
            | [key, dflt] =>
              let v := if key == "@" || key == "ARGUMENTS" then all else arg (key.toNat?.getD 0)
              if key == "@" || key == "ARGUMENTS" || key.all Char.isDigit then some (if v.isEmpty then dflt else v) else none
            | _ => match inner.splitOn ":" with
              | ["@", start] => (start.toNat?).map fun s => " ".intercalate (args.drop ((max s 1) - 1))
              | ["@", start, len] => match start.toNat?, len.toNat? with
                | some s, some l => some (" ".intercalate ((args.drop ((max s 1) - 1)).take l))
                | _, _ => none
              | _ => none
          if let some r := replaced then
            out := out ++ r
            i := i + d + 1
            continue
      else if n == '@' then out := out ++ all; i := i + 2; continue
      else if cs.extract (i + 1) (i + 10) == "ARGUMENTS".toList.toArray then out := out ++ all; i := i + 10; continue
      else if n.isDigit then
        let (num, k) := readNum (i + 1)
        out := out ++ arg num
        i := k
        continue
    out := out.push c
    i := i + 1
  return out

/-- Expand `/name args` when `name` is a template; other text is unchanged. -/
def expandPromptTemplate (templates : Array PromptTemplate) (text : String) : String :=
  if !text.startsWith "/" then text else
  let body := (text.drop 1).toString
  let name := String.ofList (body.toList.takeWhile fun c => !c.isWhitespace)
  let args := String.ofList ((body.toList.drop name.length).dropWhile Char.isWhitespace)
  match templates.find? (·.name == name) with
  | some t => substituteArgs t.content (parseCommandArgs args)
  | none => text

/-- The project resources that need trust (pi's `hasTrustRequiringProjectResources`): the settings
and resources in the project's own `.lean-agent/`, and each `.agents/skills` that skills load from
(`projectAgentsSkillDirs`). -/
def projectTrustResources (cwd : String) : IO (List String) := do
  let mut found := []
  if let some dir ← projectConfigDir cwd then
    for name in ["settings.json", "mcp.json", "extensions", "lean-extensions", "skills", "prompts", "themes", "SYSTEM.md", "APPEND_SYSTEM.md"] do
      if ← System.FilePath.pathExists s!"{dir}/{name}" then found := found ++ [s!"{dir}/{name}"]
  for dir in ← projectAgentsSkillDirs cwd do
    if ← System.FilePath.pathExists dir then found := found ++ [dir]
  return found

/-- A project needs a trust decision if it has any `projectTrustResources`. -/
def projectRequiresTrust (cwd : String) : IO Bool := return !(← projectTrustResources cwd).isEmpty

end LeanAgent
