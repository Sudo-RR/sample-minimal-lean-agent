-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Loop
import Std.Sync.Mutex

/-! The default coding tools, `read`, `bash`, `edit`, and `write`, ported from pi
(`packages/coding-agent/src/core/tools/`), MIT; see THIRD-PARTY-LICENSES. Descriptions, limits,
notices, and error texts follow pi.

Differences from pi: images are not resized or converted (BMP and oversized images are
omitted with pi's notices); path lookup skips pi's NFD variants; `edit`'s fuzzy matching
omits NFKC; and CRLF files are rewritten with CRLF throughout. -/
namespace LeanAgent
open Lean

def defaultMaxLines : Nat := 2000
def defaultMaxBytes : Nat := 50 * 1024

private def fixed1 (n d : Nat) : String :=
  let tenths := (n * 10 + d / 2) / d
  s!"{tenths / 10}.{tenths % 10}"

/-- pi's `formatSize`. -/
def formatSize (bytes : Nat) : String :=
  if bytes < 1024 then s!"{bytes}B"
  else if bytes < 1024 * 1024 then s!"{fixed1 bytes 1024}KB"
  else s!"{fixed1 bytes (1024 * 1024)}MB"

/-- Valid UTF-8 as is; invalid bytes, including a truncated final code point, become U+FFFD. -/
def decodeLossy (bytes : ByteArray) : String := Id.run do
  if let some text := String.fromUTF8? bytes then return text
  let mut result := ""
  let mut pos := 0
  while pos < bytes.size do
    let lead := bytes[pos]!
    let width := if lead < 0x80 then 1 else if lead < 0xE0 then 2 else if lead < 0xF0 then 3 else 4
    match String.fromUTF8? (bytes.extract pos (pos + width)) with
    | some t => result := result ++ t; pos := pos + width
    | none => result := result.push '�'; pos := pos + 1
  return result

def base64Encode (bytes : ByteArray) : String := Id.run do
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let sextet (n shift : Nat) : Char := alphabet[n / (64 ^ shift) % 64]!
  let mut out := ""
  let mut i := 0
  while i + 2 < bytes.size do
    let n := bytes[i]!.toNat * 65536 + bytes[i+1]!.toNat * 256 + bytes[i+2]!.toNat
    out := ((((out.push (sextet n 3)).push (sextet n 2)).push (sextet n 1)).push (sextet n 0))
    i := i + 3
  let rest := bytes.size - i
  if rest == 1 then
    let n := bytes[i]!.toNat * 65536
    out := (out.push (sextet n 3)).push (sextet n 2) ++ "=="
  else if rest == 2 then
    let n := bytes[i]!.toNat * 65536 + bytes[i+1]!.toNat * 256
    out := ((out.push (sextet n 3)).push (sextet n 2)).push (sextet n 1) ++ "="
  return out

/-! ## Paths -/

private def isUnicodeSpace (c : Char) : Bool :=
  c == ' ' || (' ' ≤ c && c ≤ ' ') || c == ' ' || c == ' ' || c == '　'

private def percentDecode (s : String) : String := Id.run do
  let hex (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none
  let cs := s.toList.toArray
  let mut bytes := ByteArray.empty
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '%' && i + 2 < cs.size then
      if let (some a, some b) := (hex cs[i+1]!, hex cs[i+2]!) then
        bytes := bytes.push (a * 16 + b).toUInt8
        i := i + 3
        continue
    bytes := bytes ++ cs[i]!.toString.toUTF8
    i := i + 1
  return decodeLossy bytes

/-- Collapse `.` and `..` segments of an absolute path, as `path.resolve` does. -/
def normalizeAbsolute (p : String) : String :=
  let parts := (p.splitOn "/").foldl (init := []) fun acc seg =>
    if seg.isEmpty || seg == "." then acc
    else if seg == ".." then acc.drop 1
    else seg :: acc
  "/" ++ "/".intercalate parts.reverse

/-- pi's `resolveToCwd`: Unicode spaces become spaces, one leading `@` is stripped, `~` expands
to the home directory, `file://` URLs become paths, and relative paths resolve against `cwd`. -/
def resolveToCwd (cwd path : String) : IO String := do
  let mut p := path.map fun c => if isUnicodeSpace c then ' ' else c
  if p.startsWith "@" then p := (p.drop 1).toString
  let home := (← IO.getEnv "HOME").getD "/"
  if p == "~" then p := home
  else if p.startsWith "~/" then p := home ++ "/" ++ (p.drop 2).toString
  if p.startsWith "file://" then p := percentDecode (p.drop 7).toString
  return normalizeAbsolute (if p.startsWith "/" then p else cwd ++ "/" ++ p)

/-- macOS screenshot names use U+202F before AM/PM, and curly apostrophes; try those spellings
when the given path does not exist. -/
def resolveReadPath (cwd path : String) : IO String := do
  let resolved ← resolveToCwd cwd path
  if ← System.FilePath.pathExists resolved then return resolved
  let amPm := (resolved.replace " AM." " AM.").replace " PM." " PM."
  for variant in [amPm, resolved.replace "'" "’", amPm.replace "'" "’"] do
    if variant != resolved && (← System.FilePath.pathExists variant) then return variant
  return resolved

/-! ## Truncation -/

structure Truncation where
  content : String
  truncated : Bool
  /-- `lines` or `bytes`, when truncated. -/
  truncatedBy : String := ""
  outputLines : Nat
  outputBytes : Nat := 0
  firstLineExceedsLimit : Bool := false
  lastLinePartial : Bool := false

/-- Keep whole lines from the head within both limits. -/
def truncateHead (text : String) (maxLines := defaultMaxLines) (maxBytes := defaultMaxBytes) : Truncation := Id.run do
  let lines := text.splitOn "\n"
  if let some first := lines.head? then
    if first.utf8ByteSize > maxBytes then
      return { content := "", truncated := true, truncatedBy := "bytes", outputLines := 0, firstLineExceedsLimit := true }
  let mut kept : Array String := #[]
  let mut bytes := 0
  let mut by_ := ""
  for line in lines do
    let cost := line.utf8ByteSize + (if kept.isEmpty then 0 else 1)
    if kept.size ≥ maxLines then by_ := "lines"; break
    if bytes + cost > maxBytes then by_ := "bytes"; break
    kept := kept.push line
    bytes := bytes + cost
  return { content := "\n".intercalate kept.toList, truncated := !by_.isEmpty, truncatedBy := by_,
           outputLines := kept.size, outputBytes := bytes }

/-- The longest suffix of `s` within `maxBytes` UTF-8 bytes: a byte cut moved forward to the
next character boundary, as pi's `truncateStringToBytesFromEnd` does. -/
def tailWithinBytes (s : String) (maxBytes : Nat) : String :=
  String.ofList (go s.toList s.utf8ByteSize)
where
  /-- Drop characters from the front of `cs`, whose size is `size` bytes, until it fits. -/
  go : List Char → Nat → List Char
    | [], _ => []
    | c :: cs, size => if size ≤ maxBytes then c :: cs else go cs (size - c.utf8Size)

/-- Keep whole lines from the tail within both limits; an oversized final line keeps its tail. -/
def truncateTail (text : String) (maxLines := defaultMaxLines) (maxBytes := defaultMaxBytes) : Truncation := Id.run do
  let lines := (text.splitOn "\n").toArray
  let lines := if lines.size > 1 && lines.back? == some "" then lines.pop else lines
  let mut kept : List String := []
  let mut bytes := 0
  let mut by_ := ""
  for line in lines.reverse do
    let cost := line.utf8ByteSize + (if kept.isEmpty then 0 else 1)
    if kept.length ≥ maxLines then by_ := "lines"; break
    if bytes + cost > maxBytes then
      by_ := "bytes"
      if kept.isEmpty then
        let tail := tailWithinBytes line maxBytes
        return { content := tail, truncated := true, truncatedBy := "bytes", outputLines := 1,
                 outputBytes := tail.utf8ByteSize, lastLinePartial := true }
      break
    kept := line :: kept
    bytes := bytes + cost
  return { content := "\n".intercalate kept, truncated := !by_.isEmpty, truncatedBy := by_,
           outputLines := kept.length, outputBytes := bytes }

/-! ## read -/

private def readSchema : Json := obj [("type", toJson "object"),
  ("properties", obj [
    ("path", obj [("type", toJson "string"), ("description", toJson "Path to the file to read (relative or absolute)")]),
    ("offset", obj [("type", toJson "number"), ("description", toJson "Line number to start reading from (1-indexed)")]),
    ("limit", obj [("type", toJson "number"), ("description", toJson "Maximum number of lines to read")])]),
  ("required", toJson #["path"])]

/-- Image type by content (pi's `mime.ts`), from the first bytes of a file. -/
def sniffImage (b : ByteArray) : Option String :=
  let at_ (i : Nat) := b.get! i
  let ascii (i n : Nat) := String.fromUTF8? (b.extract i (i + n))
  if b.size ≥ 3 && at_ 0 == 0xFF && at_ 1 == 0xD8 && at_ 2 == 0xFF && (b.size < 4 || at_ 3 != 0xF7) then some "image/jpeg"
  else if b.size ≥ 16 && b.extract 0 8 == ⟨#[0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A]⟩ && ascii 12 4 == some "IHDR" then
    -- An animated PNG (acTL before IDAT) is not inlined.
    let text := decodeLossy b
    let acTL := (text.splitOn "acTL").head!.length
    let idat := (text.splitOn "IDAT").head!.length
    if (text.splitOn "acTL").length > 1 && acTL < idat then none else some "image/png"
  else if ascii 0 6 == some "GIF87a" || ascii 0 6 == some "GIF89a" then some "image/gif"
  else if ascii 0 4 == some "RIFF" && ascii 8 4 == some "WEBP" then some "image/webp"
  else if b.size ≥ 26 && ascii 0 2 == some "BM" then some "image/bmp"
  else none

/-- Inline-image payload limit for base64 data (pi resizes to fit; this port omits instead). -/
def maxInlineImageBase64 : Nat := 4500000

/-- The spelling two paths are compared in: lower case, as macOS file systems ignore case, and
without the macOS data volume's mount point. macOS shows that volume's directories at `/`
(`/Users`, `/private`, ...) and again under `/System/Volumes/Data`, and `realPath` keeps
whichever spelling it is given. -/
def comparablePath (p : String) : String :=
  let p := p.toLower
  match p.dropPrefix? "/system/volumes/data/" with
  | some rest => "/" ++ rest.toString
  | none => p

/-- Whether a path, as `comparablePath` spells it, names its file in a way that cannot be compared
with a list of paths. macOS resolves three prefixes specially: `/.vol/<device>/<inode>` names a
file by its inode number, and `/.nofollow/` and `/.resolve/<flags>/` name the path that follows
them. Under Linux's `/proc`, `environ` and `cmdline` hold a process's environment and arguments,
which for lean-agent itself include the provider keys it was started with. -/
def isUncheckablePath (p : String) : Bool :=
  ["/.vol/", "/.nofollow/", "/.resolve/"].any (p.startsWith ·) ||
    (p.startsWith "/proc/" && (p.endsWith "/environ" || p.endsWith "/cmdline"))

/-- Whether `path` may hold credentials, given what the file system says about it: the file it
resolves to through symlinks (`real?`, `none` when it has no canonical form) and whether it is
`present`. It may when it or `real?` is one of `protectedPaths` or inside one that ends in `/`
(compared as `comparablePath` spells them); when either is an `isUncheckablePath`; and when it is
present but has no canonical form to compare. An empty list protects nothing. -/
def pathIsProtected (protectedPaths : List String) (path : String) (real? : Option String) (present : Bool) : Bool :=
  let hit (p : String) : Bool :=
    let p := comparablePath p
    isUncheckablePath p || protectedPaths.any fun q =>
      let q := comparablePath q
      p == q || (q.endsWith "/" && p.startsWith q)
  !protectedPaths.isEmpty && ((real?.isNone && present) || hit path || hit (real?.getD path))

/-- `pathIsProtected` for the file system as it is now. -/
def isProtectedPath (protectedPaths : List String) (path : String) : IO Bool := do
  if protectedPaths.isEmpty then return false
  let real? ← try pure (some (← IO.FS.realPath path).toString) catch _ => pure none
  let present ← if real?.isSome then pure true else System.FilePath.pathExists path
  return pathIsProtected protectedPaths path real? present

/-- Fail unless `path` may be shown to the model (see `isProtectedPath`); `action` is what the
calling tool was about to do, such as `read`. -/
def refuseProtectedPath (protectedPaths : List String) (action path : String) : IO Unit := do
  if ← isProtectedPath protectedPaths path then
    throw <| IO.userError s!"Refusing to {action} {path}: it may hold credentials, which would be sent to the model provider. Ask the user for the information you need instead."

/-- `read`; it refuses `protectedPaths` (see `isProtectedPath`), which pi does not. -/
def readTool (cwd : String) (protectedPaths : List String := []) : AgentTool where
  tool := { name := "read", parameters := readSchema, description :=
    s!"Read the contents of a file. Supports text files and images (jpg, png, gif, webp, bmp). Images are sent as attachments. For text files, output is truncated to {defaultMaxLines} lines or {defaultMaxBytes / 1024}KB (whichever is hit first). Use offset/limit for large files. When you need the full file, continue with offset until complete." }
  label := "read"
  execute := fun _ args signal _ => do
    if ← signal.get then throw <| IO.userError "Operation aborted"
    let rawPath := str args "path"
    let path ← resolveReadPath cwd rawPath
    refuseProtectedPath protectedPaths "read" path
    unless ← System.FilePath.pathExists path do
      throw <| IO.userError s!"ENOENT: no such file or directory, access '{path}'"
    if ← System.FilePath.isDir path then throw <| IO.userError "EISDIR: illegal operation on a directory, read"
    let bytes ← IO.FS.readBinFile path
    if let some mime := sniffImage (bytes.extract 0 4100) then
      let omitted (msg : String) : ToolResult := { content := #[.text s!"Read image file [{mime}]\n{msg}"] }
      if mime == "image/bmp" then
        return omitted "[Image omitted: could not be converted to a supported inline image format.]"
      let data := base64Encode bytes
      if data.length > maxInlineImageBase64 then
        return omitted "[Image omitted: could not be resized below the inline image size limit.]"
      return { content := #[.text s!"Read image file [{mime}]", .image data mime] }
    let lines := (decodeLossy bytes).splitOn "\n" |>.toArray
    let total := lines.size
    let offset? := (args.getObjValAs? Nat "offset").toOption
    let limit? := (args.getObjValAs? Nat "limit").toOption
    let start := match offset? with | some o => if o == 0 then 0 else o - 1 | none => 0
    if start ≥ total then
      throw <| IO.userError s!"Offset {offset?.getD 0} is beyond end of file ({total} lines total)"
    let selected := match limit? with
      | some l => lines.extract start (start + l)
      | none => lines.extract start total
    let t := truncateHead ("\n".intercalate selected.toList)
    let startDisplay := start + 1
    if t.firstLineExceedsLimit then
      let size := formatSize (selected[0]!.utf8ByteSize)
      return { content := #[.text s!"[Line {startDisplay} is {size}, exceeds {formatSize defaultMaxBytes} limit. Use bash: sed -n '{startDisplay}p' {rawPath} | head -c {defaultMaxBytes}]"] }
    if t.truncated then
      let endDisplay := startDisplay + t.outputLines - 1
      let limitNote := if t.truncatedBy == "lines" then "" else s!" ({formatSize defaultMaxBytes} limit)"
      return { content := #[.text s!"{t.content}\n\n[Showing lines {startDisplay}-{endDisplay} of {total}{limitNote}. Use offset={endDisplay + 1} to continue.]"] }
    if limit?.isSome && start + selected.size < total then
      let remaining := total - (start + selected.size)
      return { content := #[.text s!"{t.content}\n\n[{remaining} more lines in file. Use offset={start + selected.size + 1} to continue.]"] }
    return { content := #[.text t.content] }

/-! ## bash -/

private def bashSchema : Json := obj [("type", toJson "object"),
  ("properties", obj [
    ("command", obj [("type", toJson "string"), ("description", toJson "Shell command to execute")]),
    ("timeout", obj [("type", toJson "number"), ("description", toJson "Timeout in seconds (optional, no default timeout)")])]),
  ("required", toJson #["command"])]

def maxTimeoutSeconds : String := "2147483.647"

/-- SIGKILL a process group; a group that already exited needs nothing. -/
def killGroup (pid : UInt32) : IO Unit := do
  discard <| IO.Process.output { cmd := "/bin/kill", args := #["-KILL", "--", s!"-{pid}"] }

private def appendStatus (text status : String) : String := (if text.isEmpty then "" else text ++ "\n\n") ++ status

/-- Captured output: everything goes to a temp file, with a bounded tail in memory. -/
private structure Capture where
  tail : ByteArray := .empty
  totalBytes : Nat := 0
  newlines : Nat := 0
  lastByte : Option UInt8 := none

private def tailWindow : Nat := 2 * defaultMaxBytes

private partial def drainInto (h : IO.FS.Handle) (file : IO.FS.Handle) (cap : Std.Mutex Capture) : IO Unit := do
  let chunk ← h.read 8192
  unless chunk.isEmpty do
    cap.atomically do
      file.write chunk
      let c ← get
      let tail := c.tail ++ chunk
      let tail := if tail.size > tailWindow then tail.extract (tail.size - tailWindow) tail.size else tail
      set { tail, totalBytes := c.totalBytes + chunk.size, lastByte := chunk.get! (chunk.size - 1),
            newlines := c.newlines + (chunk.foldl (fun n b => if b == 10 then n + 1 else n) 0) : Capture }
    drainInto h file cap

private def randomHex16 : IO String := do
  let mut s := ""
  for _ in [:16] do
    s := s.push ("0123456789abcdef".toList[← IO.rand 0 15]!)
  return s

/-- The text pi's bash tool reports for captured output, with truncation notices. Returns the
text and whether the full output must be kept. -/
private def formatBashOutput (c : Capture) (fullPath : String) : String × Bool := Id.run do
  let totalLines := c.newlines + (if c.totalBytes > 0 && c.lastByte != some 10 then 1 else 0)
  let truncated := totalLines > defaultMaxLines || c.totalBytes > defaultMaxBytes
  let text := decodeLossy c.tail
  -- The in-memory tail may begin mid-line; it is only used when it holds the kept lines.
  let t := truncateTail text
  if !truncated then return (decodeLossy c.tail, false)
  let endLine := totalLines
  let startLine := totalLines - t.outputLines + 1
  let notice :=
    if t.lastLinePartial then
      let lineSize := formatSize (text.splitOn "\n" |>.filter (!·.isEmpty) |>.getLast?.getD "" |>.utf8ByteSize)
      s!"[Showing last {formatSize t.outputBytes} of line {endLine} (line is {lineSize}). Full output: {fullPath}]"
    else if t.truncatedBy == "lines" || (t.truncatedBy.isEmpty && totalLines > defaultMaxLines) then
      s!"[Showing lines {startLine}-{endLine} of {totalLines}. Full output: {fullPath}]"
    else s!"[Showing lines {startLine}-{endLine} of {totalLines} ({formatSize defaultMaxBytes} limit). Full output: {fullPath}]"
  return (t.content ++ "\n\n" ++ notice, true)

/-- Run `command` with `/bin/bash -c` in its own process group, stdout and stderr interleaved.
`env` is applied on top of the inherited environment (`none` unsets a variable). It has no
default so that every caller decides which credentials the shell sees; see
`CredentialPolicy.childEnv`. -/
def bashTool (cwd : String) (env : Array (String × Option String)) : AgentTool where
  tool := { name := "bash", parameters := bashSchema, description :=
    s!"Execute a bash command in the current working directory. Returns stdout and stderr. Output is truncated to last {defaultMaxLines} lines or {defaultMaxBytes / 1024}KB (whichever is hit first). If truncated, full output is saved to a temp file. Optionally provide a timeout in seconds." }
  label := "bash"
  execute := fun _ args signal _ => do
    let command := str args "command"
    let timeout? : Option JsonNumber := match field? args "timeout" with
      | some (.num n) => some n
      | _ => none
    let timeoutMs? ← match timeout? with
      | none => pure none
      | some n =>
        let ms := n.toFloat * 1000
        if !(ms > 0) || ms.isInf || ms.isNaN then throw <| IO.userError "Invalid timeout: must be a finite number of seconds"
        if ms > 2147483647 then throw <| IO.userError s!"Invalid timeout: maximum is {maxTimeoutSeconds} seconds"
        pure (some ms.ceil.toUInt64.toNat)
    unless ← System.FilePath.isDir cwd do
      throw <| IO.userError s!"Working directory does not exist: {cwd}\nCannot execute bash commands."
    let fullPath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp" |>.dropEndWhile (· == '/')}/lean-agent-bash-{← randomHex16}.log"
    IO.FS.withFile fullPath .write fun file => do
      discard <| IO.Process.output { cmd := "/bin/chmod", args := #["600", fullPath] }
      let cap ← Std.Mutex.new ({} : Capture)
      -- One pipe for both streams keeps their order; bash still receives the command unchanged.
      let child ← IO.Process.spawn {
        cmd := "/bin/sh", args := #["-c", "exec \"$0\" \"$@\" 2>&1", "/bin/bash", "-c", command]
        cwd := some cwd, env
        stdin := .null, stdout := .piped, stderr := .piped, setsid := true
      }
      let outReader ← IO.asTask (drainInto child.stdout file cap) .dedicated
      let errReader ← IO.asTask (drainInto child.stderr file cap) .dedicated
      let started ← IO.monoMsNow
      let mut exit : Option UInt32 := none
      let mut exitedAt : Option Nat := none
      let mut timedOut := false
      let mut aborted := false
      repeat
        if exit.isNone then
          if let some code ← child.tryWait then
            exit := some code
            exitedAt := some ((← IO.monoMsNow) - started)
        if exit.isSome && (← IO.hasFinished outReader) && (← IO.hasFinished errReader) then break
        if ← signal.get then aborted := true; break
        if let some ms := timeoutMs? then
          if (← IO.monoMsNow) - started ≥ ms then timedOut := true; break
        IO.sleep 10
      if timedOut || aborted then
        killGroup child.pid
        if exit.isNone then discard child.wait
        for _ in [:50] do
          if (← IO.hasFinished outReader) && (← IO.hasFinished errReader) then break
          IO.sleep 10
      file.flush
      let c ← cap.atomically get
      let (text, keep) := formatBashOutput c fullPath
      unless keep do IO.FS.removeFile fullPath
      if aborted then throw <| IO.userError (appendStatus text "Command aborted")
      if timedOut then
        let secs := (timeout?.map toString).getD "?"
        let mut status := s!"Command timed out after {secs} seconds"
        if let (some code, some at_) := (exit, exitedAt) then
          status := status ++ s!". The shell exited with code {code} after {fixed1 at_ 1000} seconds, but background processes it started kept writing output until the timeout."
        throw <| IO.userError (appendStatus text status)
      let code := exit.getD 1
      let output := if text.isEmpty then "(no output)" else text
      if code != 0 then
        return { content := #[.text (appendStatus output s!"Command exited with code {code}")], isError := true }
      return { content := #[.text output] }

/-! ## edit -/

private def editSchema : Json := obj [("type", toJson "object"),
  ("properties", obj [
    ("path", obj [("type", toJson "string"), ("description", toJson "Path to the file to edit (relative or absolute)")]),
    ("edits", obj [("type", toJson "array"),
      ("description", toJson "One or more targeted replacements. Each edit is matched against the original file, not incrementally. Do not include overlapping or nested edits. If two changes touch the same block or nearby lines, merge them into one edit instead."),
      ("items", obj [("type", toJson "object"),
        ("properties", obj [
          ("oldText", obj [("type", toJson "string"), ("description", toJson "Exact text for one targeted replacement. It must be unique in the original file and must not overlap with any other edits[].oldText in the same call.")]),
          ("newText", obj [("type", toJson "string"), ("description", toJson "Replacement text for this targeted edit.")])]),
        ("required", toJson #["oldText", "newText"])])])]),
  ("required", toJson #["path", "edits"])]

/-- pi's `prepareEditArguments`: accept `edits` as a JSON string or a single object, and fold
legacy top-level `oldText`/`newText` into `edits`. -/
def prepareEditArguments (args : Json) : Json := Id.run do
  let .obj kvs := args | return args
  let mut fields := kvs.toList
  let mut edits : Array Json := #[]
  match field? args "edits" with
  | some (.str s) => match Json.parse s with
    | .ok (.arr xs) => edits := xs
    | .ok (.obj o) => edits := #[.obj o]
    | _ => return args
  | some (.arr xs) => edits := xs
  | some (.obj o) => edits := #[.obj o]
  | _ => pure ()
  if let (some o, some n) := (field? args "oldText", field? args "newText") then
    edits := edits.push (obj [("oldText", o), ("newText", n)])
    fields := fields.filter fun (k, _) => k != "oldText" && k != "newText"
  if edits.isEmpty && (field? args "edits").isNone then return obj fields
  return obj ((fields.filter (·.1 != "edits")) ++ [("edits", toJson edits)])

private def normalizeLineEndings (s : String) : String := (s.replace "\r\n" "\n").replace "\r" "\n"

/-- pi's `normalizeForFuzzyMatch` without NFKC: per-line `trimEnd` and ASCII punctuation and spaces.
Line structure is preserved, so line numbers map back to the original. -/
def normalizeForFuzzyMatch (s : String) : String :=
  let line (l : String) : String := (l.dropEndWhile Char.isWhitespace).toString.map fun c =>
    if c == '‘' || c == '’' || c == '‚' || c == '‛' then '\''
    else if c == '“' || c == '”' || c == '„' || c == '‟' then '"'
    else if ('‐' ≤ c && c ≤ '―') || c == '−' then '-'
    else if c == ' ' || (' ' ≤ c && c ≤ ' ') || c == ' ' || c == ' ' || c == '　' then ' '
    else c
  "\n".intercalate ((s.splitOn "\n").map line)

/-- Character offset of `needle` in `hay`, if any. -/
def indexOf (hay needle : String) : Option Nat :=
  match hay.splitOn needle with
  | first :: _ :: _ => some first.length
  | _ => none

def countOccurrences (hay needle : String) : Nat := (hay.splitOn needle).length - 1

/-- Apply `edits` (LF-normalized `(oldText, newText)`) to LF-normalized content, with pi's
matching rules and error texts. -/
def applyEdits (content : String) (edits : Array (String × String)) (path : String) : Except String String := do
  let multi := edits.size > 1
  for (e, i) in edits.zipIdx do
    if e.1.isEmpty then
      throw (if multi then s!"edits[{i}].oldText must not be empty in {path}." else s!"oldText must not be empty in {path}.")
  let fuzzy := normalizeForFuzzyMatch content
  let needsFuzzy := edits.any fun e => (indexOf content e.1).isNone
  let base := if needsFuzzy then fuzzy else content
  let mut spans : Array (Nat × Nat × Nat) := #[]
  for (e, i) in edits.zipIdx do
    let target := if needsFuzzy then normalizeForFuzzyMatch e.1 else e.1
    let some start := indexOf base target
      | throw (if multi then s!"Could not find edits[{i}] in {path}. The oldText must match exactly including all whitespace and newlines."
               else s!"Could not find the exact text in {path}. The old text must match exactly including all whitespace and newlines.")
    let n := countOccurrences fuzzy (normalizeForFuzzyMatch e.1)
    if n > 1 then
      throw (if multi then s!"Found {n} occurrences of edits[{i}] in {path}. Each oldText must be unique. Please provide more context to make it unique."
             else s!"Found {n} occurrences of the text in {path}. The text must be unique. Please provide more context to make it unique.")
    spans := spans.push (start, start + target.length, i)
  let sorted := spans.qsort (fun a b => a.1 < b.1)
  for k in [1:sorted.size] do
    let (_, prevEnd, a) := sorted[k-1]!
    let (start, _, b) := sorted[k]!
    if start < prevEnd then
      throw s!"edits[{min a b}] and edits[{max a b}] overlap in {path}. Merge them into one edit or target disjoint regions."
  let chars := base.toList.toArray
  let mut out := ""
  let mut pos := 0
  for (start, stop, i) in sorted do
    out := out ++ String.ofList (chars.extract pos start).toList ++ edits[i]!.2
    pos := stop
  out := out ++ String.ofList (chars.extract pos chars.size).toList
  -- After fuzzy matching, only changed lines take the normalized text.
  let result := if !needsFuzzy then out else Id.run do
    let orig := (content.splitOn "\n").toArray
    let norm := (fuzzy.splitOn "\n").toArray
    let new := (out.splitOn "\n").toArray
    -- Lines outside the edited span are identical in `norm` and `new`; restore their originals.
    let prefixLen := (List.range (min norm.size new.size)).find? (fun j => norm[j]! != new[j]!) |>.getD (min norm.size new.size)
    let suffixLen := (List.range (min norm.size new.size - prefixLen)).find?
      (fun j => norm[norm.size - 1 - j]! != new[new.size - 1 - j]!) |>.getD (min norm.size new.size - prefixLen)
    "\n".intercalate (orig.extract 0 prefixLen ++ new.extract prefixLen (new.size - suffixLen) ++
      orig.extract (orig.size - suffixLen) orig.size).toList
  if result == content then
    throw (if multi then s!"No changes made to {path}. The replacements produced identical content."
           else s!"No changes made to {path}. The replacement produced identical content. This might indicate an issue with special characters or the text not existing as expected.")
  return result

/-- `edit`; like `read`, it refuses `protectedPaths`: it reads the file, and its error texts say
whether a guessed text occurs in it. -/
def editTool (cwd : String) (lock : Std.Mutex Unit) (protectedPaths : List String := []) : AgentTool where
  tool := { name := "edit", parameters := editSchema, description :=
    "Edit a single file using exact text replacement. Every edits[].oldText must match a unique, non-overlapping region of the original file. If two changes affect the same block or nearby lines, merge them into one edit instead of emitting overlapping edits. Do not include large unchanged regions just to connect distant changes." }
  label := "edit"
  prepareArguments := some prepareEditArguments
  execute := fun _ args signal _ => do
    if ← signal.get then throw <| IO.userError "Operation aborted"
    let rawPath := str args "path"
    let edits := ((args.getObjValAs? (Array Json) "edits").toOption.getD #[]).map fun e =>
      (normalizeLineEndings (str e "oldText"), normalizeLineEndings (str e "newText"))
    if edits.isEmpty then throw <| IO.userError "Edit tool input is invalid. edits must contain at least one replacement."
    let path ← resolveToCwd cwd rawPath
    refuseProtectedPath protectedPaths "edit" path
    lock.atomically do
      unless (← System.FilePath.pathExists path) && !(← System.FilePath.isDir path) do
        throw <| IO.userError s!"Could not edit file: {rawPath}. Error code: {if ← System.FilePath.isDir path then "EISDIR" else "ENOENT"}."
      let raw ← IO.FS.readFile path
      let (bom, text) := if raw.startsWith "﻿" then ("﻿", (raw.drop 1).toString) else ("", raw)
      let crlf := (text.splitOn "\r\n").length > 1
      let updated ← IO.ofExcept <| (applyEdits (normalizeLineEndings text) edits rawPath).mapError IO.userError
      IO.FS.writeFile path (bom ++ if crlf then updated.replace "\n" "\r\n" else updated)
    return { content := #[.text s!"Successfully replaced {edits.size} block(s) in {rawPath}."] }

/-! ## write -/

private def writeSchema : Json := obj [("type", toJson "object"),
  ("properties", obj [
    ("path", obj [("type", toJson "string"), ("description", toJson "Path to the file to write (relative or absolute)")]),
    ("content", obj [("type", toJson "string"), ("description", toJson "Content to write to the file")])]),
  ("required", toJson #["path", "content"])]

def writeTool (cwd : String) (lock : Std.Mutex Unit) : AgentTool where
  tool := { name := "write", parameters := writeSchema, description :=
    "Write content to a file. Creates the file if it doesn't exist, overwrites if it does. Automatically creates parent directories." }
  label := "write"
  execute := fun _ args signal _ => do
    if ← signal.get then throw <| IO.userError "Operation aborted"
    let rawPath := str args "path"
    let path ← resolveToCwd cwd rawPath
    lock.atomically do
      if let some parent := (System.FilePath.mk path).parent then IO.FS.createDirAll parent
      IO.FS.writeFile path (str args "content")
    return { content := #[.text s!"Successfully wrote to {rawPath}"] }

/-- One-line summaries and guidelines for the system prompt, in pi's words. -/
def toolSnippet : String → Option String
  | "read" => some "Read file contents"
  | "bash" => some "Execute bash commands (ls, grep, find, etc.)"
  | "edit" => some "Make precise file edits with exact text replacement, including multiple disjoint edits in one call"
  | "write" => some "Create or overwrite files"
  | "grep" => some "Search file contents for patterns (respects .gitignore)"
  | "find" => some "Find files by glob pattern (respects .gitignore)"
  | "ls" => some "List directory contents"
  | _ => none

def toolGuidelines : String → List String
  | "read" => ["Use read to examine files instead of cat or sed."]
  | "bash" => ["You can inspect LEAN_AGENT_* environment variables for current model and session details."]
  | "edit" => ["Use edit for targeted changes. Batch changes to one file in a single call.",
      "Each edits[].oldText must exactly and uniquely match the original file. Keep matches short and non-overlapping; merge nearby changes without including large unchanged regions."]
  | "write" => ["Use write only for new files or complete rewrites."]
  | _ => []

def defaultToolNames : List String := ["read", "bash", "edit", "write"]

/-- The built-in tools by name, in the given order; edits and writes share one mutation lock.
`bashEnv` goes to `bashTool`, and `protectedPaths` to `readTool` and `editTool`. -/
def codingTools (cwd : String) (names : List String) (bashEnv : Array (String × Option String))
    (protectedPaths : List String) : IO (Array AgentTool) := do
  let lock ← Std.Mutex.new ()
  return (names.filterMap fun
    | "read" => some (readTool cwd protectedPaths)
    | "bash" => some (bashTool cwd bashEnv)
    | "edit" => some (editTool cwd lock protectedPaths)
    | "write" => some (writeTool cwd lock)
    | _ => none).toArray

end LeanAgent
