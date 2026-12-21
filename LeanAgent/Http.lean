-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Core

/-! Process and HTTP plumbing shared by providers: abortable subprocesses, streaming HTTP through
curl, and Server-Sent Events parsing. Secrets travel in private temporary files, never on a
command line. -/
namespace LeanAgent
open Lean

/-- Outcome of an abortable subprocess. -/
structure ProcessResult where
  exitCode : UInt32
  stdout : String
  stderr : String
  aborted : Bool

private partial def readAllHandle (h : IO.FS.Handle) (acc : ByteArray := .empty) : IO ByteArray := do
  let chunk ← h.read 65536
  if chunk.isEmpty then return acc else readAllHandle h (acc ++ chunk)

/-- Run a process to completion, killing it if `signal` is set meanwhile. -/
def runAbortable (cmd : String) (args : Array String) (signal : AbortSignal)
    (env : Array (String × Option String) := #[]) (cwd : Option String := none) : IO ProcessResult := do
  let child ← IO.Process.spawn { cmd, args, env, cwd, stdin := .null, stdout := .piped, stderr := .piped }
  let out ← IO.asTask (readAllHandle child.stdout) .dedicated
  let err ← IO.asTask (readAllHandle child.stderr) .dedicated
  let mut aborted := false
  -- `tryWait` reaps the process, so keep its exit code rather than waiting again.
  let mut exit : Option UInt32 := none
  repeat
    if let some c ← child.tryWait then exit := some c; break
    if ← signal.get then
      child.kill
      aborted := true
      break
    IO.sleep 20
  let code ← match exit with | some c => pure c | none => child.wait
  let text (t : Task (Except IO.Error ByteArray)) : IO String := do
    match ← IO.wait t with
    | .ok b => pure (String.fromUTF8? b |>.getD "")
    | .error _ => pure ""
  return { exitCode := code, stdout := ← text out, stderr := ← text err, aborted }

/-! ## Server-Sent Events -/

structure SseEvent where
  event : String := ""
  data : String := ""
  deriving Inhabited, BEq, Repr

/-- Incremental SSE parser: feed lines; a blank line dispatches the pending event. -/
structure SseParser where
  event : String := ""
  data : Array String := #[]

def SseParser.feed (p : SseParser) (raw : String) : SseParser × Option SseEvent :=
  let line := (raw.dropEndWhile (fun c => c == '\r' || c == '\n')).toString
  if line.isEmpty then
    if p.data.isEmpty && p.event.isEmpty then ({}, none)
    else ({}, some { event := p.event, data := "\n".intercalate p.data.toList })
  else if line.startsWith ":" then (p, none)
  else
    let (name, value) := match line.splitOn ":" with
      | name :: rest => (name, ":".intercalate rest)
      | [] => (line, "")
    let value := if value.startsWith " " then (value.drop 1).toString else value
    match name with
    | "event" => ({ p with event := value }, none)
    | "data" => ({ p with data := p.data.push value }, none)
    | _ => (p, none)

/-! ## Streaming HTTP through curl -/

structure HttpResult where
  status : Nat
  /-- The body when the status is not 2xx, for error messages. -/
  errorBody : String := ""
  aborted : Bool := false
  /-- curl's exit code and message for transport failures. -/
  transportError : Option String := none

private def statusFromHeaders (text : String) : Nat :=
  -- The last status line wins (redirects and 100-continue add earlier ones).
  let lines := (text.splitOn "\n").filter (·.startsWith "HTTP/")
  match lines.getLast? with
  | some l => ((l.splitOn " ")[1]?.bind (·.toNat?)).getD 0
  | none => 0

/-- POST `body` and hand each response line to `onLine` as it arrives, unless the response is an
HTTP error, whose body is returned instead. Headers (with credentials) go through a private file. -/
def curlStream (url : String) (headers : Array (String × String)) (body : Json) (timeoutSeconds : Nat)
    (signal : AbortSignal) (onLine : String → IO Unit) : IO HttpResult := do
  for (k, v) in headers do
    if k.contains '\n' || v.contains '\n' || v.contains '\r' then
      throw <| IO.userError s!"Header {k} contains a newline."
  IO.FS.withTempFile fun bodyH bodyPath => IO.FS.withTempFile fun headH headPath =>
      IO.FS.withTempFile fun _ dumpPath => do
    bodyH.putStr body.compress
    bodyH.flush
    for (k, v) in headers do headH.putStr s!"{k}: {v}\n"
    headH.flush
    let args := #["--disable", "--silent", "--show-error", "--no-buffer", "--max-time", toString timeoutSeconds,
      "--connect-timeout", "15", "--request", "POST", "--header", "@" ++ headPath.toString,
      "--data-binary", "@" ++ bodyPath.toString, "--dump-header", dumpPath.toString, "--url", url]
    let child ← IO.Process.spawn {
      cmd := "curl", args, stdin := .null, stdout := .piped, stderr := .piped }
    let status ← IO.mkRef (none : Option Nat)
    let errorBody ← IO.mkRef ""
    let reader ← IO.asTask (prio := .dedicated) do
      repeat
        let line ← child.stdout.getLine
        if line.isEmpty then break
        let s ← match ← status.get with
          | some s => pure s
          | none => do
            let s := statusFromHeaders (← IO.FS.readFile dumpPath)
            status.set (some s)
            pure s
        if 200 ≤ s && s < 300 then onLine line else errorBody.modify (· ++ line)
    let stderrTask ← IO.asTask (readAllHandle child.stderr) .dedicated
    let mut aborted := false
    let mut exit : Option UInt32 := none
    repeat
      if let some c ← child.tryWait then exit := some c; break
      if ← signal.get then
        child.kill
        aborted := true
        break
      IO.sleep 10
    let code ← match exit with | some c => pure c | none => child.wait
    if let .error e ← IO.wait reader then
      unless aborted do throw e
    let stderr := match ← IO.wait stderrTask with
      | .ok b => (String.fromUTF8? b).getD ""
      | .error _ => ""
    let finalStatus := match ← status.get with
      | some s => s
      | none => 0
    let finalStatus ← if finalStatus == 0 then
        pure (statusFromHeaders (← IO.FS.readFile dumpPath)) else pure finalStatus
    return { status := finalStatus, errorBody := ← errorBody.get, aborted,
             transportError := if code != 0 && !aborted then some s!"curl {code}: {stderr.trimAscii}" else none }

/-- Parse a provider error body: `{"error":{"message":...}}`, `{"error":"..."}`, or `{"message":...}`. -/
def errorMessageOf (body : String) : String :=
  match Json.parse body with
  | .ok j =>
    let nested := (field? j "error").bind fun e => match e with
      | .str s => some s
      | e => (e.getObjValAs? String "message").toOption
    (nested <|> (j.getObjValAs? String "message").toOption).getD body.trimAscii.toString
  | .error _ => body.trimAscii.toString

end LeanAgent
