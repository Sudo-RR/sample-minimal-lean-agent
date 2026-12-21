-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Tools
import LeanAgent.SystemPrompt
import LeanAgent.Credentials

/-! The optional `grep`, `find`, and `ls` tools, ported from pi
(`packages/coding-agent/src/core/tools/` `grep.ts`, `find.ts`, `ls.ts`, and
`utils/tools-manager.ts`), MIT; see THIRD-PARTY-LICENSES. `grep` runs ripgrep and `find` runs fd.
Unlike pi, which downloads the latest release unchecked, lean-agent prefers installed binaries and
downloads only pinned releases whose SHA-256 it checks (see SECURITY.md). `ls` approximates the ICU
collation pi's `localeCompare` sort uses. -/
namespace LeanAgent
open Lean

/-! ## Shared helpers -/

/-- `truncateHead` with only the byte limit, as these tools call it. -/
private def truncateBytes (text : String) : Truncation := truncateHead text (maxLines := 1000000000)

private def withNotices (output : String) (notices : List String) : String :=
  if notices.isEmpty then output else output ++ "\n\n[" ++ ". ".intercalate notices ++ "]"

private def utf16Width (c : Char) : Nat := if c.toNat ≥ 0x10000 then 2 else 1

/-- pi's `truncateLine`: at most 500 UTF-16 units, never splitting a surrogate pair. -/
def truncateLine (line : String) (maxChars := 500) : String × Bool := Id.run do
  if (line.toList.map utf16Width).sum ≤ maxChars then return (line, false)
  let mut kept := ""
  let mut used := 0
  for c in line.toList do
    if used + utf16Width c > maxChars then break
    kept := kept.push c
    used := used + utf16Width c
  return (kept ++ "... [truncated]", true)

def base64Decode (s : String) : Option ByteArray := Id.run do
  let value (c : Char) : Option Nat :=
    if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
    else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
    else if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat + 52)
    else if c == '+' then some 62 else if c == '/' then some 63 else none
  let mut out := ByteArray.empty
  let mut acc := 0
  let mut bits := 0
  for c in s.toList do
    if c == '=' || c.isWhitespace then continue
    let some v := value c | return none
    acc := acc * 64 + v
    bits := bits + 6
    if bits ≥ 8 then
      bits := bits - 8
      out := out.push (acc / 2 ^ bits % 256).toUInt8
      acc := acc % 2 ^ bits
  return some out

/-- Relative path from `base` to `target`, both absolute and normalized. -/
def relativePath (base target : String) : String :=
  let b := (base.splitOn "/").filter (!·.isEmpty)
  let t := (target.splitOn "/").filter (!·.isEmpty)
  let common := ((b.zip t).takeWhile fun (x, y) => x == y).length
  "/".intercalate (List.replicate (b.length - common) ".." ++ t.drop common)

private def basename (p : String) : String := ((p.splitOn "/").filter (!·.isEmpty)).getLast?.getD p

private def floorLimit (args : Json) (key : String) (default : Nat) : Nat :=
  match field? args key with
  | some (.num n) => if n.mantissa ≤ 0 then 1 else max 1 (n.toFloat.floor.toUInt64.toNat)
  | _ => default

/-- Kill `child` if `signal` is set before `finished`. -/
private def watchAbort (child : IO.Process.Child cfg) (signal : AbortSignal) (finished : IO.Ref Bool) : IO Unit := do
  discard <| IO.asTask (prio := .dedicated) do
    repeat
      if ← finished.get then break
      if ← signal.get then child.kill; break
      IO.sleep 20

private partial def readStderr (h : IO.FS.Handle) (acc : String := "") : IO String := do
  let line ← h.getLine
  if line.isEmpty then return acc else readStderr h (acc ++ line)

/-! ## Locating rg and fd (pi's `ensureTool`, with pinned downloads) -/

/-- One platform's release archive, pinned by its SHA-256 and that of the binary inside. -/
structure PinnedAsset where
  /-- A `releasePlatform` value, such as `aarch64-darwin`. -/
  platform : String
  file : String
  archiveSha256 : String
  binarySha256 : String
  deriving Repr

structure ExternalTool where
  name : String
  repo : String
  binary : String
  systemNames : List String
  /-- The pinned release tag. -/
  tag : String
  assets : List PinnedAsset

/-! The pins below come from `scripts/pin-search-tools.sh`, which downloads each archive and
checks it against the GitHub release API's digest (and, for ripgrep, the release's `.sha256`
files) before hashing it and the binary inside. -/

def rgTool : ExternalTool where
  name := "ripgrep"
  repo := "BurntSushi/ripgrep"
  binary := "rg"
  systemNames := ["rg"]
  tag := "16.0.0"
  assets := [
    ⟨"aarch64-darwin", "ripgrep-16.0.0-aarch64-apple-darwin.tar.gz",
      "5a145656d5067144001bfce6648767fd3254599aa736f1ffdb7fb907760b8ca1", "de3a7aa933fb5f2ddfcbf6043b4276fe59d0df08bc91d9003e64050e834e4b24"⟩,
    ⟨"x86_64-darwin", "ripgrep-16.0.0-x86_64-apple-darwin.tar.gz",
      "aa9183b0e0bfac03c5818895ad18b75001c402d230063898abfe5a58cd413caa", "dabb6baa856f1c84690d87485618f536d13412fab097057390cce46988832cb4"⟩,
    ⟨"aarch64-linux", "ripgrep-16.0.0-aarch64-unknown-linux-musl.tar.gz",
      "374f1886be881e8e8683d7107278f7af1b6017fda75eb97de71f5783f42b0110", "f2d163ba909715818890c754b4faef6cff0d67025b503577a4700f8177b8dc12"⟩,
    ⟨"x86_64-linux", "ripgrep-16.0.0-x86_64-unknown-linux-musl.tar.gz",
      "54268ab4643c00a290a29b0086066d64b3f56236dd805ec64629a86f9bd29fd0", "a60f4ad2206cb0234c077d9789231fd8a0f9895ff2e2dbbb3d2c944dc14b2613"⟩]

def fdTool : ExternalTool where
  name := "fd"
  repo := "sharkdp/fd"
  binary := "fd"
  systemNames := ["fd", "fdfind"]
  tag := "v10.5.2"
  assets := [
    ⟨"aarch64-darwin", "fd-v10.5.2-aarch64-apple-darwin.tar.gz",
      "81bf98a16d3d7230e4a9123fcede243d71ea31a577113476ed43f1cdf4773162", "e913dd665759feeb4572896c87b8052e6d55989e35a412c1dd9ce60e1e0e5791"⟩,
    ⟨"x86_64-darwin", "fd-v10.5.2-x86_64-apple-darwin.tar.gz",
      "0f02e6000a8c896cd254cf4dccc7da1e604e77a32c6783609eed5e4cb07785e3", "3060edfa6cc9e2c240e96b2d766ef8050d9b56e1325a32fe41991614dd5ced20"⟩,
    ⟨"aarch64-linux", "fd-v10.5.2-aarch64-unknown-linux-musl.tar.gz",
      "63ea52cb31586e6d98efa2f06d73d542f16c7d0c4af0f07b579aaf9714cf907a", "3f27a82f32ccbaef516abca257bc026ea5011ff4f25e2c20a31318be5e0f0dd7"⟩,
    ⟨"x86_64-linux", "fd-v10.5.2-x86_64-unknown-linux-musl.tar.gz",
      "7e2d07fa2b8807642aaec67b7e2972a9fbe4db26fcb340a7372392db42b26694", "bd664fa3c5c4919234adf2b489c4b7ec47282e8e926c012e3f67112cf9f8c182"⟩]

private def runQuiet (cmd : String) (args : Array String) : IO (Option IO.Process.Output) := do
  try return some (← IO.Process.output { cmd, args }) catch _ => return none

/-- `aarch64` or `x86_64`, then `darwin` or `linux`, as `PinnedAsset.platform` names them. -/
def releasePlatform : IO (Option String) := do
  let os := (← runQuiet "uname" #["-s"]).map (·.stdout.trimAscii.toString)
  let arch := (← runQuiet "uname" #["-m"]).map (·.stdout.trimAscii.toString)
  let a := match arch with
    | some "arm64" | some "aarch64" => some "aarch64"
    | some "x86_64" => some "x86_64"
    | _ => none
  return match os, a with
    | some "Darwin", some a => some s!"{a}-darwin"
    | some "Linux", some a => some s!"{a}-linux"
    | _, _ => none

/-- A file's SHA-256 in lowercase hex, from `sha256sum` or `shasum -a 256`. -/
def sha256File (path : String) : IO (Option String) := do
  for (cmd, args) in [("sha256sum", #[path]), ("shasum", #["-a", "256", path])] do
    if let some out ← runQuiet cmd args then
      -- sha256sum marks a line with `\` when the file name needs escaping.
      let h := (((out.stdout.splitOn " ").head?.getD "").dropWhile (· == '\\')).toString.toLower
      if out.exitCode == 0 && h.length == 64 then return some h
  return none

/-- Extract a checked `archive` into `tmp`, check the binary, and move it to `dest` with mode 755. -/
private def installExtracted (archive : String) (asset : PinnedAsset) (binary dest : String) (tmp : System.FilePath) :
    IO (Except String Unit) := do
  let x ← IO.Process.output { cmd := "tar", args := #["xzf", archive, "-C", tmp.toString] }
  if x.exitCode != 0 then return .error s!"could not extract {asset.file}: {x.stderr.trimAscii}"
  let dir := ((asset.file.dropSuffix? ".tar.gz").map (·.toString)).getD asset.file
  let some bin ← [tmp / dir / binary, tmp / binary].findM? (·.pathExists) | return .error s!"{binary} not found in {asset.file}"
  let some binHash ← sha256File bin.toString | return .error s!"could not hash {binary}"
  if binHash != asset.binarySha256 then
    return .error s!"SHA-256 mismatch for {binary} in {asset.file}: expected {asset.binarySha256}, got {binHash}"
  let chmod ← IO.Process.output { cmd := "chmod", args := #["755", bin.toString] }
  if chmod.exitCode != 0 then return .error s!"could not make {binary} executable: {chmod.stderr.trimAscii}"
  IO.FS.rename bin dest
  return .ok ()

/-- Check `archive` against `asset`, extract it in a fresh directory next to `dest`, check the
binary, and move it to `dest` with mode 755. Nothing is extracted from an archive that fails
the check, and nothing is installed on any failure. -/
def installFromArchive (archive : String) (asset : PinnedAsset) (binary dest : String) : IO (Except String Unit) := do
  let some got ← sha256File archive | return .error "neither sha256sum nor shasum is available to check the download"
  if got != asset.archiveSha256 then
    return .error s!"SHA-256 mismatch for {asset.file}: expected {asset.archiveSha256}, got {got}"
  let some parent := (System.FilePath.mk dest).parent | return .error s!"no directory for {dest}"
  let tmp := parent / s!".extract-{binary}-{← IO.monoNanosNow}"
  IO.FS.createDir tmp
  let result ← try installExtracted archive asset binary dest tmp catch e => pure (.error (toString e))
  try IO.FS.removeDirAll tmp catch _ => pure ()
  return result

/-- A working system binary, else `binDir/<binary>` if its SHA-256 matches this platform's pin,
else (unless `offline`) the pinned release, downloaded over HTTPS only, checked, and installed
there. A copy in `binDir` that does not match (an unchecked older download or a replaced file) is never run; a checked download replaces it. The error is empty when there is no
specific reason to report. -/
def locateTool (tool : ExternalTool) (binDir : String) (offline : Bool) : IO (Except String String) := do
  for name in tool.systemNames do
    -- A missing command does not throw; it exits nonzero.
    if let some out ← runQuiet name #["--version"] then
      if out.exitCode == 0 then return .ok name
  let some platform ← releasePlatform | return .error ""
  let some asset := tool.assets.find? (·.platform == platform) | return .error ""
  let local_ := s!"{binDir}/{tool.binary}"
  if (← System.FilePath.pathExists local_) && (← sha256File local_) == some asset.binarySha256 then return .ok local_
  if offline then return .error ""
  let archive := s!"{binDir}/.download-{← IO.monoNanosNow}-{asset.file}"
  let result ← try
      IO.FS.createDirAll binDir
      let dl ← IO.Process.output { cmd := "curl", args := #["--silent", "--show-error", "--fail", "--location",
        "--proto", "=https", "--proto-redir", "=https", "--max-time", "120", "--output", archive,
        s!"https://github.com/{tool.repo}/releases/download/{tool.tag}/{asset.file}"] }
      if dl.exitCode != 0 then pure (.error "")
      else pure ((← installFromArchive archive asset tool.binary local_).map fun () => local_)
    catch _ => pure (.error "")
  try IO.FS.removeFile archive catch _ => pure ()
  return result

/-- `locateTool` in `<agentDir>/bin`; `LEAN_AGENT_OFFLINE` also turns downloads off. -/
def ensureTool (tool : ExternalTool) (offline : Bool) : IO (Except String String) := do
  let env := ((← IO.getEnv "LEAN_AGENT_OFFLINE").map String.toLower).getD ""
  locateTool tool s!"{← agentDir}/bin" (offline || ["1", "true", "yes"].contains env)

/-- `ensureTool`'s path, or pi's `message` with the reason appended. -/
private def requireTool (tool : ExternalTool) (offline : Bool) (message : String) : IO String := do
  match ← ensureTool tool offline with
  | .ok path => return path
  | .error "" => throw <| IO.userError message
  | .error why => throw <| IO.userError s!"{message}: {why}"

/-! ## grep -/

private def grepSchema : Json := obj [("type", toJson "object"), ("required", toJson #["pattern"]),
  ("properties", obj [
    ("pattern", obj [("type", toJson "string"), ("description", toJson "Search pattern (regex or literal string)")]),
    ("path", obj [("type", toJson "string"), ("description", toJson "Directory or file to search (default: current directory)")]),
    ("glob", obj [("type", toJson "string"), ("description", toJson "Filter files by glob pattern relative to path, e.g. 'src/**/*.ts'. Without '/', e.g. '*.ts', it matches file names at any depth")]),
    ("ignoreCase", obj [("type", toJson "boolean"), ("description", toJson "Case-insensitive search (default: false)")]),
    ("literal", obj [("type", toJson "boolean"), ("description", toJson "Treat pattern as literal string instead of regex (default: false)")]),
    ("context", obj [("type", toJson "number"), ("description", toJson "Number of lines to show before and after each match (default: 0)")]),
    ("limit", obj [("type", toJson "number"), ("description", toJson "Maximum number of matches to return (default: 100)")])])]

private def rgText (d : Json) : String :=
  match (d.getObjValAs? String "text").toOption with
  | some t => t
  | none => match (d.getObjValAs? String "bytes").toOption.bind base64Decode with
    | some b => decodeLossy b
    | none => ""

/-- Strip leading `./` runs from a glob, keeping a leading `!`. -/
private def stripDotSlash (g : String) : String :=
  let (neg, rest) := if g.startsWith "!" then ("!", (g.drop 1).toString) else ("", g)
  let rec go (s : String) (fuel : Nat) : String :=
    match fuel with
    | 0 => s
    | n + 1 => if s.startsWith "./" then go (s.drop 2).toString n else s
  neg ++ go rest rest.length

private structure GrepState where
  lines : Array String := #[]
  outputBytes : Nat := 0
  lineCount : Nat := 0
  matchCount : Nat := 0
  limitHit : Bool := false
  matchLimitReached : Bool := false
  trailingContextEnd : Nat := 0
  lastFile : String := ""
  linesTruncated : Bool := false
  done : Bool := false

/-- `grep`; with `offline`, a missing ripgrep is not downloaded. It refuses to search
`protectedPaths` (see `isProtectedPath`), and leaves their lines out of a wider search. -/
def grepTool (cwd : String) (offline := false) (protectedPaths : List String := []) : AgentTool where
  tool := { name := "grep", parameters := grepSchema, description :=
    s!"Search file contents for a pattern. Returns matching lines with file paths and line numbers. Respects .gitignore. Output is truncated to 100 matches or {defaultMaxBytes / 1024}KB (whichever is hit first). Long lines are truncated to 500 chars." }
  label := "grep"
  execute := fun _ args signal _ => do
    if ← signal.get then throw <| IO.userError "Operation aborted"
    let rg ← requireTool rgTool offline "ripgrep (rg) is not available and could not be downloaded"
    let rawPath := str args "path"
    let searchPath ← resolveToCwd cwd (if rawPath.isEmpty then "." else rawPath)
    refuseProtectedPath protectedPaths "search" searchPath
    unless ← System.FilePath.pathExists searchPath do throw <| IO.userError s!"Path not found: {searchPath}"
    let isDir ← System.FilePath.isDir searchPath
    let context := match field? args "context" with
      | some (.num n) => if n.toFloat ≥ 1 then n.toFloat.floor.toUInt64.toNat else 0
      | _ => 0
    let limit := floorLimit args "limit" 100
    let flag (k : String) := (args.getObjValAs? Bool k).toOption.getD false
    let glob := str args "glob"
    let rgArgs := #["--no-config", "--json", "--line-number", "--color=never", "--hidden"] ++
      (if flag "ignoreCase" then #["--ignore-case"] else #[]) ++ (if flag "literal" then #["--fixed-strings"] else #[]) ++
      (if glob.isEmpty then #[] else #["--glob", stripDotSlash glob]) ++
      (if context > 0 then #["--context", toString context] else #[]) ++
      #["--", str args "pattern", if isDir then "." else searchPath]
    let child ← IO.Process.spawn { cmd := rg, args := rgArgs, cwd := if isDir then some searchPath else none,
                                    stdin := .null, stdout := .piped, stderr := .piped }
    let finished ← IO.mkRef false
    watchAbort child signal finished
    let stderrTask ← IO.asTask (readStderr child.stderr) .dedicated
    let formatPath (p : String) : String :=
      if isDir then
        let r := relativePath searchPath (normalizeAbsolute (searchPath ++ "/" ++ p))
        if !r.isEmpty && !r.startsWith ".." then r else basename p
      else basename p
    let mut st : GrepState := {}
    let mut killedForLimit := false
    -- The file last checked against `protectedPaths`, and the answer.
    let mut checked : String × Bool := ("", false)
    repeat
      let line ← child.stdout.getLine
      if line.isEmpty then break
      if st.done || line.trimAscii.toString.isEmpty then continue
      let .ok ev := Json.parse line | continue
      let kind := str ev "type"
      unless kind == "match" || kind == "context" do continue
      let data := (field? ev "data").getD (obj [])
      let file := rgText ((field? data "path").getD (obj []))
      let some lineNo := (data.getObjValAs? Nat "line_number").toOption | continue
      if file.isEmpty then continue
      -- Lines of a credential file are left out silently: a notice would tell the model that the
      -- pattern occurs in it.
      let absolute := if isDir then normalizeAbsolute (searchPath ++ "/" ++ file) else searchPath
      if absolute != checked.1 then checked := (absolute, ← isProtectedPath protectedPaths absolute)
      if checked.2 then continue
      let text := rgText ((field? data "lines").getD (obj []))
      let isMatch := kind == "match"
      let push (s : GrepState) (asMatch : Bool) : GrepState :=
        let sanitized := ((text.dropSuffix? "\r\n").map (·.toString)) <|> ((text.dropSuffix? "\n").map (·.toString)) <|>
          ((text.dropSuffix? "\r").map (·.toString)) |>.getD text
        let (t, cut) := truncateLine sanitized
        let rendered := if asMatch then s!"{formatPath file}:{lineNo}: {t}" else s!"{formatPath file}-{lineNo}- {t}"
        let keep := s.outputBytes ≤ defaultMaxBytes + 1
        { s with lastFile := file, linesTruncated := s.linesTruncated || cut,
                 lines := if keep then s.lines.push rendered else s.lines,
                 outputBytes := s.outputBytes + rendered.utf8ByteSize + 1, lineCount := s.lineCount + 1 }
      if !st.limitHit then
        st := push st isMatch
        if isMatch then
          st := { st with matchCount := st.matchCount + 1 }
          if st.matchCount ≥ limit then
            st := { st with limitHit := true, trailingContextEnd := lineNo + context }
      else
        let inWindow := file == st.lastFile && lineNo ≤ st.trailingContextEnd
        if inWindow then st := push st false
        if isMatch then st := { st with matchLimitReached := true }
        if st.matchLimitReached && !(inWindow && lineNo < st.trailingContextEnd) then
          st := { st with done := true }
          killedForLimit := true
          child.kill
    let code ← child.wait
    finished.set true
    let stderr := match ← IO.wait stderrTask with | .ok s => s | .error _ => ""
    if ← signal.get then throw <| IO.userError "Operation aborted"
    if !killedForLimit && code != 0 && code != 1 then
      throw <| IO.userError (if stderr.trimAscii.isEmpty then s!"ripgrep exited with code {code}" else stderr.trimAscii.toString)
    if st.matchCount == 0 then return { content := #[.text "No matches found"] }
    let t := truncateBytes ("\n".intercalate st.lines.toList)
    let notices := (if st.matchLimitReached then [s!"{limit} matches limit reached. Use limit={limit * 2} for more, or refine pattern"] else []) ++
      (if t.truncated then [s!"{formatSize defaultMaxBytes} limit reached"] else []) ++
      (if st.linesTruncated then ["Some lines truncated to 500 chars. Use read tool to see full lines"] else [])
    return { content := #[.text (withNotices t.content notices)] }

/-! ## find -/

private def findSchema : Json := obj [("type", toJson "object"), ("required", toJson #["pattern"]),
  ("properties", obj [
    ("pattern", obj [("type", toJson "string"), ("description", toJson "Glob pattern relative to the search directory, e.g. 'src/**/*.ts'. Without '/', e.g. '*.ts', it matches file names at any depth")]),
    ("path", obj [("type", toJson "string"), ("description", toJson "Directory to search in (default: current directory)")]),
    ("limit", obj [("type", toJson "number"), ("description", toJson "Maximum number of results (default: 1000)")])])]

private def insideGitRepo (dir : String) : IO Bool := do
  let parts := (dir.splitOn "/").filter (!·.isEmpty)
  for n in (List.range (parts.length + 1)).reverse do
    if ← System.FilePath.pathExists ("/" ++ "/".intercalate (parts.take n) ++ "/.git") then return true
  return false

/-- Backslash-escape glob metacharacters in a literal path. -/
private def escapeGlob (s : String) : String :=
  s.foldl (init := "") fun acc c => if "\\*?[]{}".contains c then (acc.push '\\').push c else acc.push c

/-- `find`; with `offline`, a missing fd is not downloaded. -/
def findTool (cwd : String) (offline := false) : AgentTool where
  tool := { name := "find", parameters := findSchema, description :=
    s!"Search for files by glob pattern. Returns matching file paths relative to the search directory. Respects .gitignore. Output is truncated to 1000 results or {defaultMaxBytes / 1024}KB (whichever is hit first)." }
  label := "find"
  execute := fun _ args signal _ => do
    if ← signal.get then throw <| IO.userError "Operation aborted"
    let rawPath := str args "path"
    let searchPath ← resolveToCwd cwd (if rawPath.isEmpty then "." else rawPath)
    let limit := floorLimit args "limit" 1000
    let fd ← requireTool fdTool offline "fd is not available and could not be downloaded"
    if ← signal.get then throw <| IO.userError "Operation aborted"
    let mut pattern := str args "pattern"
    while pattern.startsWith "./" do pattern := (pattern.drop 2).toString
    let isPathPattern := pattern.contains '/'
    let ignoreCase := pattern == pattern.toLower
    let relativePattern := isPathPattern && !pattern.startsWith "/"
    let finalPattern := if relativePattern then
      escapeGlob (searchPath.dropEndWhile (· == '/')).toString ++ "/" ++ pattern else pattern
    let fdArgs := #["--color=never", "--hidden"] ++ (if ← insideGitRepo searchPath then #[] else #["--no-require-git"]) ++
      #["--glob", "--max-results", toString (limit + 1)] ++ (if isPathPattern then #["--full-path"] else #[]) ++
      (if relativePattern && ignoreCase then #["--ignore-case"] else #[]) ++ #["--", finalPattern, searchPath]
    let child ← IO.Process.spawn { cmd := fd, args := fdArgs, stdin := .null, stdout := .piped, stderr := .piped }
    let finished ← IO.mkRef false
    watchAbort child signal finished
    let stderrTask ← IO.asTask (readStderr child.stderr) .dedicated
    let mut stored : Array String := #[]
    let mut count := 0
    let mut bytes := 0
    let mut limitReached := false
    repeat
      let raw ← child.stdout.getLine
      if raw.isEmpty then break
      let line := raw.trimAscii.toString
      if line.isEmpty then continue
      let trailing := line.endsWith "/"
      let rel := if line.startsWith "/" then relativePath searchPath line else line
      let rel := if trailing && !rel.endsWith "/" then rel ++ "/" else rel
      if count == limit then
        limitReached := true
        continue
      count := count + 1
      if bytes ≤ defaultMaxBytes + 1 then stored := stored.push rel
      bytes := bytes + rel.utf8ByteSize + 1
    let code ← child.wait
    finished.set true
    let stderr := match ← IO.wait stderrTask with | .ok s => s | .error _ => ""
    if ← signal.get then throw <| IO.userError "Operation aborted"
    if code != 0 && count == 0 then
      throw <| IO.userError (if stderr.trimAscii.isEmpty then s!"fd exited with code {code}" else stderr.trimAscii.toString)
    if count == 0 then return { content := #[.text "No files found matching pattern"] }
    let t := truncateBytes ("\n".intercalate stored.toList)
    let notices := (if limitReached then [s!"{limit} results limit reached. Use limit={limit * 2} for more, or refine pattern"] else []) ++
      (if t.truncated then [s!"{formatSize defaultMaxBytes} limit reached"] else [])
    return { content := #[.text (withNotices t.content notices)] }

/-! ## ls -/

private def lsSchema : Json := obj [("type", toJson "object"),
  ("properties", obj [
    ("path", obj [("type", toJson "string"), ("description", toJson "Directory to list (default: current directory)")]),
    ("limit", obj [("type", toJson "number"), ("description", toJson "Maximum number of entries to return (default: 500)")])])]

/-- Collation key approximating ICU root order on lowercased names: punctuation (in ICU's
order), then digits, then letters, then other characters by code point. -/
def collationKey (name : String) : List Nat :=
  let punctuation := "_-,;:!?.'\"()[]{}@*/\\&#%`^+<=>|~$".toList
  name.toLower.toList.map fun c =>
    match punctuation.idxOf? c with
    | some i => 1000 + i
    | none =>
      if c.isWhitespace then 500
      else if c.isDigit then 2000 + c.toNat
      else if c.isAlpha then 3000 + c.toNat
      else 10000 + c.toNat

private def keyLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then keyLe as bs else a < b

def lsTool (cwd : String) : AgentTool where
  tool := { name := "ls", parameters := lsSchema, description :=
    s!"List directory contents. Returns entries sorted alphabetically, with '/' suffix for directories. Includes dotfiles. Output is truncated to 500 entries or {defaultMaxBytes / 1024}KB (whichever is hit first)." }
  label := "ls"
  execute := fun _ args signal _ => do
    if ← signal.get then throw <| IO.userError "Operation aborted"
    let rawPath := str args "path"
    let dir ← resolveToCwd cwd (if rawPath.isEmpty then "." else rawPath)
    let limit := floorLimit args "limit" 500
    unless ← System.FilePath.pathExists dir do throw <| IO.userError s!"Path not found: {dir}"
    unless ← System.FilePath.isDir dir do throw <| IO.userError s!"Not a directory: {dir}"
    let entries ← try System.FilePath.readDir dir catch e => throw <| IO.userError s!"Cannot read directory: {e}"
    let names := (entries.map (·.fileName)).toList.mergeSort fun a b => keyLe (collationKey a) (collationKey b)
    let mut results : Array String := #[]
    let mut limitReached := false
    for name in names do
      if results.size ≥ limit then
        limitReached := true
        break
      -- Broken symlinks fail to stat and are skipped, as pi does.
      let path : System.FilePath := s!"{dir}/{name}"
      let isDir ← try pure (some (← path.isDir)) catch _ => pure none
      let exists_ ← path.pathExists
      match isDir with
      | some d => if exists_ then results := results.push (name ++ if d then "/" else "")
      | none => pure ()
    if results.isEmpty then return { content := #[.text "(empty directory)"] }
    let t := truncateBytes ("\n".intercalate results.toList)
    let notices := (if limitReached then [s!"{limit} entries limit reached. Use limit={limit * 2} for more"] else []) ++
      (if t.truncated then [s!"{formatSize defaultMaxBytes} limit reached"] else [])
    return { content := #[.text (withNotices t.content notices)] }

def allToolNames : List String := ["read", "bash", "edit", "write", "grep", "find", "ls"]

/-- Every built-in tool by name, in the given order. `bash` gets `bashEnv`, then `credentials`'
overrides, so that it never sees a credential variable that is not passed through; `read`,
`edit`, and `grep` refuse `credentialPaths` unless `credentials.allowRead`. -/
def builtinTools (cwd : String) (names : List String) (bashEnv : Array (String × Option String) := #[])
    (credentials : CredentialPolicy := {}) (offline := false) : IO (Array AgentTool) := do
  let protectedPaths ← if credentials.allowRead then pure [] else credentialPaths
  let core ← codingTools cwd names (bashEnv ++ credentials.childEnv) protectedPaths
  return names.toArray.filterMap fun n => match n with
    | "grep" => some (grepTool cwd offline protectedPaths)
    | "find" => some (findTool cwd offline)
    | "ls" => some (lsTool cwd)
    | other => core.find? (·.name == other)

end LeanAgent
