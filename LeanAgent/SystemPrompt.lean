-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Tools

/-! The coding agent's system prompt, ported from pi
(`packages/coding-agent/src/core/system-prompt.ts` and `resource-loader.ts`), MIT; see
THIRD-PARTY-LICENSES. pi's `<docs>` section, which points into the installed npm package, and skills
are not ported. -/
namespace LeanAgent

def defaultPreamble :=
  "You are a coding assistant running inside lean-agent, a minimal coding agent harness. Help users inspect files, run commands, and modify code."

/-- `LEAN_AGENT_DIR`, else `~/.lean-agent` (pi's layout, in lean-agent's own directory). -/
def agentDir : IO String := do
  if let some d ← IO.getEnv "LEAN_AGENT_DIR" then
    if !d.isEmpty then return d
  return s!"{(← IO.getEnv "HOME").getD ""}/.lean-agent"

/-- `p` with its symlinks resolved, or normalized as written when it does not exist. -/
def canonicalPath (p : String) : IO String := do
  try pure (← IO.FS.realPath p).toString catch _ => pure (normalizeAbsolute p)

/-- `cwd`'s own configuration directory, `<cwd>/.lean-agent`, unless that is the agent directory
`agent` itself. In the home directory the two coincide, and the files there are the user's global
ones: they are not project resources, and they need no trust decision. pi keeps the two apart by
putting its global files in `~/.pi/agent`. -/
def projectConfigDirIn (agent cwd : String) : IO (Option String) := do
  let dir := s!"{cwd}/.lean-agent"
  return if (← canonicalPath dir) == (← canonicalPath agent) then none else some dir

/-- The project's configuration directory, if it has one of its own (see `projectConfigDirIn`). -/
def projectConfigDir (cwd : String) : IO (Option String) := do projectConfigDirIn (← agentDir) cwd

def contextFileNames : List String := ["AGENTS.override.md", "AGENTS.md", "AGENTS.MD", "CLAUDE.md", "CLAUDE.MD"]

private def readOptional (path : String) : IO (Option String) := do
  if (← System.FilePath.pathExists path) && !(← System.FilePath.isDir path) then
    let text ← IO.FS.readFile path
    return some (if text.startsWith "﻿" then (text.drop 1).toString else text)
  return none

private def firstContextFile (dir : String) (protectedPaths : List String) (onSkip : String → IO Unit) :
    IO (Option (String × String)) := do
  -- The files skipped so far: on a file system that ignores case, two of the names are one file.
  let mut skipped : List String := []
  for name in contextFileNames do
    let path := s!"{dir}/{name}"
    if (← System.FilePath.pathExists path) && (← isProtectedPath protectedPaths path) then
      let real ← canonicalPath path
      unless skipped.contains real do
        skipped := real :: skipped
        onSkip path
      continue
    if let some text ← readOptional path then return some (path, text)
  return none

/-- The global agent-directory file, then one per directory from the filesystem root down to `cwd`.
Context files load for untrusted projects too, and a project can ship one as a link to a
credential file, whose text would then go into the system prompt. So a file that
`isProtectedPath protectedPaths` is not read, and `onSkip` is told its path. -/
def loadProjectContextFiles (cwd : String) (protectedPaths : List String := [])
    (onSkip : String → IO Unit := fun _ => pure ()) : IO (Array (String × String)) := do
  let parts := (cwd.splitOn "/").filter (!·.isEmpty)
  let ancestors := (List.range (parts.length + 1)).map fun n => "/" ++ "/".intercalate (parts.take n)
  let mut files := #[]
  for dir in (← agentDir) :: ancestors do
    if let some (path, text) ← firstContextFile (if dir == "/" then "" else dir) protectedPaths onSkip then
      unless files.any (·.1 == path) do files := files.push (path, text)
  return files

private def tagged (name content : String) : String := s!"<{name}>\n{content}\n</{name}>"

/-- pi's prompt as a preamble and named sections, in pi's order: tools, rules, addendum, project
context, skills, cwd. A custom prompt replaces the preamble and drops the tools and rules sections.
`snippets` and `guidelines` add extension tools' prompt lines. -/
def systemPromptParts (cwd : String) (tools : List String) (custom : Option String := none)
    (addendum : List String := []) (contextFiles : Array (String × String) := #[]) (skills : Option String := none)
    (snippets : List (String × String) := []) (guidelines : List String := []) : String × Array (String × String) := Id.run do
  let mut sections : Array (String × String) := #[]
  if custom.isNone then
    let lines := tools.filterMap fun t => ((toolSnippet t) <|> snippets.lookup t).map (s!"- {t}: " ++ ·)
    let listing := if lines.isEmpty then "(none)" else "\n".intercalate lines
    sections := sections.push ("tools", tagged "tools" s!"{listing}\n\nAdditional tools may be available.")
    let fileTools := ["grep", "find", "ls"]
    let rules := (if tools.contains "bash" && !tools.any fileTools.contains
        then ["Use bash for file operations like ls, rg, find"] else []) ++
      tools.flatMap toolGuidelines ++ guidelines ++ ["Be concise in your responses", "Show file paths clearly when working with files"]
    let rules := rules.foldl (fun acc r => let r := r.trimAscii.toString
      if r.isEmpty || acc.contains r then acc else acc ++ [r]) []
    sections := sections.push ("rules", tagged "rules" ("\n".intercalate (rules.map ("- " ++ ·))))
  unless addendum.isEmpty do sections := sections.push ("addendum", tagged "addendum" ("\n\n".intercalate addendum))
  unless contextFiles.isEmpty do
    let files := contextFiles.toList.map fun (path, text) =>
      s!"<project_instructions path=\"{path}\">\n{text}\n</project_instructions>"
    sections := sections.push ("project_context", tagged "project_context"
      ("Project-specific instructions and guidelines:\n\n" ++ "\n\n".intercalate files))
  if let some sk := skills then sections := sections.push ("skills", tagged "skills" sk)
  sections := sections.push ("cwd", tagged "cwd" cwd)
  return (custom.getD defaultPreamble, sections)

/-- The rendered prompt: preamble and sections joined by blank lines. -/
def buildSystemPrompt (cwd : String) (tools : List String) (custom : Option String := none)
    (addendum : List String := []) (contextFiles : Array (String × String) := #[]) (skills : Option String := none) : String :=
  let (preamble, sections) := systemPromptParts cwd tools custom addendum contextFiles skills
  "\n\n".intercalate ((preamble :: sections.toList.map (·.2)).filter (!·.isEmpty))

/-- `SYSTEM.md` and `APPEND_SYSTEM.md` from the agent directory, when present. -/
def loadPromptFiles : IO (Option String × List String) := do
  let dir ← agentDir
  return (← readOptional s!"{dir}/SYSTEM.md", (← readOptional s!"{dir}/APPEND_SYSTEM.md").toList)

end LeanAgent
