-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.AgentSession
import Std.Sync.Mutex

/-! The interactive terminal UI, after pi's `packages/coding-agent/src/modes/interactive/`, MIT; see
THIRD-PARTY-LICENSES. A core port of pi's behavior in its "regular" layout: finished messages and
tool calls go to the terminal's scrollback; the streaming response, running tools, queued messages,
the editor, autocomplete or selectors, and the footer are redrawn below them. Keys follow pi's
defaults. -/
namespace LeanAgent
open Lean

/-! ## Terminal -/

def esc := "\x1b["
def dimText (s : String) : String := s!"\x1b[2m{s}\x1b[22m"
def boldText (s : String) : String := s!"\x1b[1m{s}\x1b[22m"
def color (code : Nat) (s : String) : String := s!"\x1b[{code}m{s}\x1b[39m"
def red := color 31
def yellow := color 33
def cyan := color 36
def green := color 32

/-! ## Untrusted text

Model output, tool arguments and results, file contents, provider errors, session files, and
extension messages can hold terminal control sequences: an OSC 52 clipboard write, a window
title, cursor moves or `\r` that overwrite a tool header, SGR codes that hide text, or bidi
overrides that reorder it. lean-agent removes them in two places, unlike pi: `plainText` at each
source, before the text is styled, and `terminalLine` on every line `Ui.print` writes, which
keeps only the TUI's own styling. -/

private def isBidiControl (c : Char) : Bool :=
  c.val == 0x061C || c.val == 0x200E || c.val == 0x200F || (0x202A ≤ c.val && c.val ≤ 0x202E) ||
    (0x2066 ≤ c.val && c.val ≤ 0x2069)

/-- `s` without terminal control sequences or control characters, keeping `\n` and `\t`, and
keeping a CSI sequence (`ESC [` parameters final) only when `keepCsi` accepts it. Removed: CSI
sequences, 7- and 8-bit; OSC, DCS, SOS, PM, and APC strings up to BEL or ST (or the end); other
ESC sequences; C0 and C1 controls and DEL; and bidirectional formatting characters. -/
def stripControls (keepCsi : String → Bool) (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let v (j : Nat) : Nat := (cs[j]?.map (·.val.toNat)).getD 0
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let n := v i
    let next := v (i + 1)
    -- OSC, DCS, SOS, PM, APC: ESC ] P X ^ _, or their 8-bit forms, then a string ended by BEL or ST.
    let stringStart :=
      if n == 0x1B && [0x5D, 0x50, 0x58, 0x5E, 0x5F].contains next then some (i + 2)
      else if [0x9D, 0x90, 0x98, 0x9E, 0x9F].contains n then some (i + 1) else none
    if let some start := stringStart then
      let mut j := start
      while j < cs.size && v j != 0x07 && v j != 0x9C && !(v j == 0x1B && v (j + 1) == 0x5C) do j := j + 1
      i := if j < cs.size && v j == 0x1B then j + 2 else j + 1
      continue
    -- CSI: ESC [ or 0x9B, parameter and intermediate bytes, then a final byte.
    let csiStart := if n == 0x1B && next == 0x5B then some (i + 2) else if n == 0x9B then some (i + 1) else none
    if let some start := csiStart then
      let mut j := start
      while j < cs.size && 0x20 ≤ v j && v j ≤ 0x3F do j := j + 1
      if j < cs.size && 0x40 ≤ v j && v j ≤ 0x7E then
        let seq := String.ofList (cs.extract i (j + 1)).toList
        if keepCsi seq then out := out ++ seq
        i := j + 1
      else i := j
      continue
    -- Any other ESC sequence: intermediate bytes, then one final byte.
    if n == 0x1B then
      let mut j := i + 1
      while j < cs.size && 0x20 ≤ v j && v j ≤ 0x2F do j := j + 1
      i := if j < cs.size && 0x30 ≤ v j && v j ≤ 0x7E then j + 1 else j
      continue
    unless (n < 0x20 && c != '\n' && c != '\t') || (0x7F ≤ n && n ≤ 0x9F) || isBidiControl c do out := out.push c
    i := i + 1
  return out

/-- Untrusted text as plain text: no control sequences, and no control characters but `\n` and `\t`. -/
def plainText (s : String) : String := stripControls (fun _ => false) s

/-- `s` as one line of plain text, for one field of a message. Each field is made plain by itself,
so that an unterminated control sequence in it cannot hide the text that follows it. -/
def fieldText (s : String) : String :=
  (plainText s).map fun c => if c == '\n' || c == '\t' then ' ' else c

/-- The SGR parameters of the TUI's own styling. Conceal (8) and other colors are not among them. -/
private def tuiSgrParams : List String :=
  ["0", "1", "2", "22", "3", "23", "7", "27", "31", "32", "33", "35", "36", "39", "90", "48;5;236", "49"]

/-- A line as the TUI writes it: of its control sequences only the TUI's own styling survives. -/
def terminalLine (line : String) : String :=
  stripControls (fun seq => seq.startsWith "\x1b[" && seq.endsWith "m" && tuiSgrParams.contains ((seq.drop 2).dropEnd 1).toString) line

/-- Visible length, ignoring ANSI escape sequences. -/
def visibleLength (s : String) : Nat := Id.run do
  let mut n := 0
  let mut inEsc := false
  for c in s.toList do
    if inEsc then
      if c.isAlpha || c == '~' then inEsc := false
    else if c == '\x1b' then inEsc := true
    else n := n + 1
  return n

/-- Cut to `width` visible columns, keeping escape sequences. -/
def truncateVisible (s : String) (width : Nat) : String := Id.run do
  let mut n := 0
  let mut out := ""
  let mut inEsc := false
  for c in s.toList do
    if inEsc then
      out := out.push c
      if c.isAlpha || c == '~' then inEsc := false
    else if c == '\x1b' then inEsc := true; out := out.push c
    else
      if n ≥ width then break
      out := out.push c
      n := n + 1
  return out ++ "\x1b[0m"

/-- Wrap plain text to `width` columns at spaces, splitting words longer than a line. -/
def wrapText (text : String) (width : Nat) : Array String := Id.run do
  let width := max 10 width
  let mut out := #[]
  for line in text.splitOn "\n" do
    let mut cur := ""
    for word in line.splitOn " " do
      let mut w := word
      while w.length > width do
        if !cur.isEmpty then out := out.push cur; cur := ""
        out := out.push (w.take width).toString
        w := (w.drop width).toString
      if cur.isEmpty then cur := w
      else if cur.length + 1 + w.length ≤ width then cur := cur ++ " " ++ w
      else out := out.push cur; cur := w
    out := out.push cur
  return out

/-- Run `stty` on the controlling terminal (`IO.Process.output` would give it `/dev/null` as stdin). -/
def stty (args : Array String) : IO String := do
  let child ← IO.Process.spawn { cmd := "stty", args, stdin := .inherit, stdout := .piped, stderr := .null }
  let out ← child.stdout.readToEnd
  discard <| child.wait
  return out.trimAscii.toString

def terminalSize : IO (Nat × Nat) := do
  try
    let out ← stty #["size"]
    match (out.splitOn " ").map String.toNat? with
    | [some r, some c] => return (r, c)
    | _ => return (24, 80)
  catch _ => return (24, 80)

def setRawMode : IO String := do
  let saved ← stty #["-g"]
  discard <| stty #["-icanon", "-echo", "-isig", "-ixon", "-icrnl", "-iexten", "min", "1"]
  return saved

def restoreMode (saved : String) : IO Unit := do
  discard <| stty #[saved]

/-! ## Keys -/

inductive Key where
  | char (c : Char)
  | enter | altEnter | newline | tab | shiftTab | backspace | delete | escape
  | up | down | left | right | home | «end» | wordLeft | wordRight | altUp | pageUp | pageDown
  | ctrl (c : Char)
  | paste (text : String)
  deriving BEq, Inhabited

def ss3Key : Char → Key
  | 'H' => .home | 'F' => .«end» | 'A' => .up | 'B' => .down | 'C' => .right | 'D' => .left | _ => .escape

/-- Parse one key from the front of the buffer; `none` means more bytes are needed. -/
def parseKey (bs : List Char) (escTimedOut : Bool) : Option (Key × List Char) :=
  match bs with
  | [] => none
  | '\x1b' :: rest =>
    match rest with
    | [] => if escTimedOut then some (.escape, []) else none
    | '[' :: '2' :: '0' :: '0' :: '~' :: more =>
      -- Bracketed paste runs to ESC [ 2 0 1 ~.
      let rec findEnd (xs : List Char) (acc : List Char) : Option (String × List Char) :=
        match xs with
        | '\x1b' :: '[' :: '2' :: '0' :: '1' :: '~' :: tail => some (String.ofList acc.reverse, tail)
        | x :: tail => findEnd tail (x :: acc)
        | [] => none
      (findEnd more []).map fun (t, tail) => (.paste t, tail)
    | '[' :: more =>
      let (params, tail) := more.span fun c => c.isDigit || c == ';'
      match tail with
      | [] => if escTimedOut then some (.escape, rest) else none
      | f :: tail' =>
        let p := String.ofList params
        let key := match f, p with
          | 'A', "1;3" => Key.altUp | 'A', _ => .up
          | 'B', _ => .down
          | 'C', "1;3" | 'C', "1;5" => .wordRight | 'C', _ => .right
          | 'D', "1;3" | 'D', "1;5" => .wordLeft | 'D', _ => .left
          | 'H', _ => .home | 'F', _ => .«end» | 'Z', _ => .shiftTab
          | '~', "3" => .delete | '~', "1" | '~', "7" => .home | '~', "4" | '~', "8" => .«end»
          | '~', "5" => .pageUp | '~', "6" => .pageDown
          | '~', "13;2" => .newline
          | _, _ => .ctrl '?'
        some (key, tail')
    | 'O' :: f :: tail => some (ss3Key f, tail)
    | '\r' :: tail => some (.altEnter, tail)
    | 'b' :: tail => some (.wordLeft, tail)
    | 'f' :: tail => some (.wordRight, tail)
    | '\x7f' :: tail => some (.ctrl 'w', tail)
    | c :: tail => some (.ctrl c, tail)
  | '\r' :: rest => some (.enter, rest)
  | '\n' :: rest => some (.newline, rest)
  | '\t' :: rest => some (.tab, rest)
  | '\x7f' :: rest => some (.backspace, rest)
  | '\x08' :: rest => some (.backspace, rest)
  | c :: rest =>
    if c.toNat < 32 then some (.ctrl (Char.ofNat (c.toNat + 96)), rest) else some (.char c, rest)

/-! ## Editor -/

structure Editor where
  text : String := ""
  cursor : Nat := 0
  history : Array String := #[]
  browsing : Option Nat := none
  draft : String := ""
  deriving Inhabited

namespace Editor

def chars (e : Editor) : Array Char := e.text.toList.toArray

def insert (e : Editor) (s : String) : Editor :=
  let cs := e.chars
  let cur := min e.cursor cs.size
  { e with text := String.ofList (cs.extract 0 cur).toList ++ s ++ String.ofList (cs.extract cur cs.size).toList,
           cursor := cur + s.length, browsing := none }

def deleteRange (e : Editor) (a b : Nat) : Editor :=
  let cs := e.chars
  { e with text := String.ofList (cs.extract 0 a).toList ++ String.ofList (cs.extract b cs.size).toList, cursor := a, browsing := none }

def lineStart (e : Editor) : Nat := Id.run do
  let cs := e.chars
  let mut i := min e.cursor cs.size
  while i > 0 && cs[i - 1]! != '\n' do i := i - 1
  return i

def lineEnd (e : Editor) : Nat := Id.run do
  let cs := e.chars
  let mut i := e.cursor
  while i < cs.size && cs[i]! != '\n' do i := i + 1
  return i

def wordLeft (e : Editor) : Nat := Id.run do
  let cs := e.chars
  let mut i := e.cursor
  while i > 0 && cs[i - 1]!.isWhitespace do i := i - 1
  while i > 0 && !cs[i - 1]!.isWhitespace do i := i - 1
  return i

def wordRight (e : Editor) : Nat := Id.run do
  let cs := e.chars
  let mut i := e.cursor
  while i < cs.size && cs[i]!.isWhitespace do i := i + 1
  while i < cs.size && !cs[i]!.isWhitespace do i := i + 1
  return i

def onFirstLine (e : Editor) : Bool := !(e.chars.extract 0 e.cursor).contains '\n'
def onLastLine (e : Editor) : Bool := !(e.chars.extract e.cursor e.chars.size).contains '\n'

/-- Move vertically within the text, keeping the column. -/
def moveLine (e : Editor) (down : Bool) : Editor := Id.run do
  let cs := e.chars
  let start := e.lineStart
  let col := e.cursor - start
  if down then
    let stop := e.lineEnd
    if stop ≥ cs.size then return e
    let nextStart := stop + 1
    let mut nextEnd := nextStart
    while nextEnd < cs.size && cs[nextEnd]! != '\n' do nextEnd := nextEnd + 1
    return { e with cursor := min (nextStart + col) nextEnd }
  else
    if start == 0 then return e
    let prevEnd := start - 1
    let mut prevStart := prevEnd
    while prevStart > 0 && cs[prevStart - 1]! != '\n' do prevStart := prevStart - 1
    return { e with cursor := min (prevStart + col) prevEnd }

/-- Up/down: browse history at the first or last line, else move between lines (pi's rules). -/
def historyUp (e : Editor) : Editor :=
  if e.onFirstLine && (e.text.isEmpty || e.browsing.isSome || e.cursor == 0) then
    let next := (e.browsing.map (· + 1)).getD 0
    match e.history[next]? with
    | some h => { e with text := h, cursor := 0, browsing := some next, draft := if e.browsing.isNone then e.text else e.draft }
    | none => e
  else if e.onFirstLine then { e with cursor := 0 } else e.moveLine false

def historyDown (e : Editor) : Editor :=
  match e.browsing with
  | some i => if e.onLastLine then
      if i == 0 then { e with text := e.draft, cursor := e.draft.length, browsing := none }
      else let t := e.history[i - 1]!; { e with text := t, cursor := t.length, browsing := some (i - 1) }
    else e.moveLine true
  | none => if e.onLastLine then { e with cursor := e.chars.size } else e.moveLine true

def remember (e : Editor) (t : String) : Editor :=
  if t.isEmpty || e.history[0]? == some t then e else { e with history := (#[t] ++ e.history).extract 0 100 }

def clear (e : Editor) : Editor := { e with text := "", cursor := 0, browsing := none }

end Editor

/-! ## UI state -/

structure SelectItem where
  value : String
  label : String
  detail : String := ""
  deriving Inhabited

structure Selector where
  title : String
  items : Array SelectItem
  filter : String := ""
  selected : Nat := 0
  onPick : String → IO Unit
  onCancel : IO Unit := pure ()

def Selector.visible (s : Selector) : Array SelectItem :=
  let f := s.filter.toLower
  if f.isEmpty then s.items else s.items.filter fun i =>
    ((i.label.toLower ++ " " ++ i.detail.toLower).splitOn f).length > 1

structure UiState where
  editor : Editor := {}
  selector : Option Selector := none
  liveText : String := ""
  liveThinking : String := ""
  running : Array (String × String) := #[]
  working : Bool := false
  workingLabel : String := "Working"
  spinner : Nat := 0
  expandTools : Bool := false
  hideThinking : Bool := false
  drawn : Nat := 0
  width : Nat := 80
  rows : Nat := 24
  lastCtrlC : Nat := 0
  quit : Bool := false
  autocomplete : Nat := 0
  statuses : Array (String × String) := #[]
  queued : Array String × Array String := (#[], #[])
  lastStatus : Bool := false

abbrev Ui := Std.Mutex UiState

/-! ## Rendering -/

def shortenHome (p : String) : IO String := do
  let home := (← IO.getEnv "HOME").getD ""
  if !home.isEmpty && p.startsWith home then return "~" ++ (p.drop home.length).toString
  return p

def gitBranch (cwd : String) : IO (Option String) := do
  let parts := (cwd.splitOn "/").filter (!·.isEmpty)
  for n in (List.range (parts.length + 1)).reverse do
    let head := "/" ++ "/".intercalate (parts.take n) ++ "/.git/HEAD"
    if ← System.FilePath.pathExists head then
      let t := (← IO.FS.readFile head).trimAscii.toString
      return some (((t.dropPrefix? "ref: refs/heads/").map (·.toString)).getD "detached")
  return none

def formatCount (n : Nat) : String :=
  if n < 1000 then toString n
  else if n < 10000 then s!"{n / 1000}.{n % 1000 / 100}k"
  else if n < 1000000 then s!"{n / 1000}k"
  else if n < 10000000 then s!"{n / 1000000}.{n % 1000000 / 100000}M"
  else s!"{n / 1000000}M"

private def fixed3 (f : Float) : String :=
  let n := (f * 1000).round.toUInt64.toNat
  s!"{n / 1000}.{String.ofList (List.replicate (3 - min 3 (toString (n % 1000)).length) '0')}{n % 1000}"

/-- pi's two footer lines. -/
def footerLines (s : AgentSession) (width : Nat) (statuses : Array (String × String)) : IO (Array String) := do
  let st ← (← s.session.get).get
  let branch ← gitBranch s.cfg.cwd
  let line1 := plainText ((← shortenHome s.cfg.cwd) ++ (branch.map (s!" ({·})")).getD "" ++ (st.name.map (s!" • {·}")).getD "")
  let msgs := (← s.context.get).messages
  let total := msgs.foldl (init := ((0 : Nat), (0 : Nat), (0 : Nat), (0 : Nat), (0.0 : Float))) fun (i, o, r, w, c) m =>
    match m with
    | .assistant a => (i + a.usage.input, o + a.usage.output, r + a.usage.cacheRead, w + a.usage.cacheWrite, c + a.usage.cost.total)
    | _ => (i, o, r, w, c)
  let (i, o, r, w, c) := total
  let (tokens, window) ← s.contextUsage
  let ctx := if window == 0 then "?" else
    let pct := tokens * 1000 / window
    s!"{pct / 10}.{pct % 10}%/{formatCount window} (auto)"
  let stats := " ".intercalate ((if i > 0 then [s!"↑{formatCount i}"] else []) ++ (if o > 0 then [s!"↓{formatCount o}"] else []) ++
    (if r > 0 then [s!"R{formatCount r}"] else []) ++ (if w > 0 then [s!"W{formatCount w}"] else []) ++
    (if c > 0 then [s!"${fixed3 c}"] else []) ++ [ctx])
  let t ← s.thinking.get
  let right := plainText <| match ← s.model.get with
    | some m =>
      if m.reasoning then s!"{m.id} • {if t == "off" then "thinking off" else t}" else m.id
    | none => "no-model"
  let gap := if width > stats.length + right.length then width - stats.length - right.length else 2
  let line2 := stats ++ String.ofList (List.replicate (max 2 gap) ' ') ++ right
  let line3 := if statuses.isEmpty then #[] else #[plainText (" ".intercalate (statuses.qsort (·.1 < ·.1) |>.map (·.2)).toList)]
  return (#[dimText (truncateVisible line1 width), dimText (truncateVisible line2 width)] ++ line3.map (dimText ∘ (truncateVisible · width)))

def builtinCommands : List (String × String) := [
  ("model", "Select model (opens selector UI)"), ("thinking", "Set thinking level"), ("session", "Show session info and stats"),
  ("name", "Set session display name"), ("copy", "Copy last agent message to clipboard"),
  ("export", "Export session (HTML default, or specify path: .html/.jsonl)"), ("hotkeys", "Show all keyboard shortcuts"),
  ("fork", "Create a new fork from a previous user message"), ("clone", "Duplicate the current session at the current position"),
  ("tree", "Navigate session tree (switch branches)"), ("new", "Start a new session"),
  ("compact", "Manually compact the session context"), ("resume", "Resume another session"),
  ("reload", "Not ported: restart lean-agent to reload resources"), ("quit", "Quit lean-agent")]

def AgentSession.commandEntries (s : AgentSession) : IO (Array (String × String)) := do
  let ext := (← (← s.extensions.get).commands).map fun (_, c) => (c.name, s!"[ext] {c.description}")
  return builtinCommands.toArray ++ s.cfg.templates.map (fun t => (t.name, s!"[u] {t.description}")) ++ ext ++
    s.cfg.skills.map fun k => (s!"skill:{k.name}", s!"[u] {k.description}")

/-- Autocomplete entries for a `/` prefix with no space yet. -/
def completions (s : AgentSession) (text : String) : IO (Array (String × String)) := do
  if !text.startsWith "/" || text.contains ' ' || text.contains '\n' then return #[]
  let q := (text.drop 1).toString.toLower
  return (← s.commandEntries).filter fun (n, _) => n.toLower.startsWith q || (n.toLower.splitOn q).length > 1

def spinnerFrames : Array String := #["⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏"]

/-- The redrawn region below the scrollback. -/
def bottomLines (s : AgentSession) (u : UiState) : IO (Array String) := do
  let w := u.width
  let mut lines : Array String := #[]
  -- Streaming response and running tools.
  let liveRoom := max 3 (u.rows / 2)
  if !u.liveThinking.isEmpty && !u.hideThinking then
    let t := wrapText (plainText u.liveThinking) (w - 1)
    lines := lines ++ (t.extract (t.size - min t.size 4) t.size).map (fun l => dimText s!"\x1b[3m{l}\x1b[23m")
  else if !u.liveThinking.isEmpty then lines := lines.push (dimText "\x1b[3mThinking...\x1b[23m")
  if !u.liveText.isEmpty then
    let t := wrapText (plainText u.liveText) (w - 1)
    lines := lines ++ t.extract (t.size - min t.size liveRoom) t.size
  for (_, header) in u.running do lines := lines.push (yellow "⋯ " ++ truncateVisible header (w - 2))
  -- Queued messages.
  let (steer, follow) := u.queued
  unless steer.isEmpty && follow.isEmpty do
    lines := lines.push ""
    for m in steer do lines := lines.push (dimText (truncateVisible (plainText s!"Steering: {(m.splitOn "\n").head!}") w))
    for m in follow do lines := lines.push (dimText (truncateVisible (plainText s!"Follow-up: {(m.splitOn "\n").head!}") w))
    lines := lines.push (dimText "↳ Alt+Up to edit all queued messages")
  -- Editor or selector.
  let borderColor := if u.editor.text.startsWith "!" then 35 else 90
  let label := if u.working then s!" {spinnerFrames[u.spinner % spinnerFrames.size]!} {u.workingLabel} " else ""
  let top := "──" ++ label ++ String.ofList (List.replicate (w - min w (2 + label.length)) '─')
  lines := lines.push (color borderColor top)
  match u.selector with
  | some sel =>
    lines := lines.push (boldText (plainText sel.title) ++ (if sel.filter.isEmpty then "" else dimText s!"  filter: {plainText sel.filter}"))
    let vis := sel.visible
    let start := if sel.selected ≥ 8 then sel.selected - 7 else 0
    for (item, i) in (vis.extract start (start + 8)).zipIdx do
      let mark := if i + start == sel.selected then cyan "→ " else "  "
      let detail := if item.detail.isEmpty then "" else dimText s!"  {plainText item.detail}"
      lines := lines.push (truncateVisible (mark ++ plainText item.label ++ detail) w)
    if vis.isEmpty then lines := lines.push (dimText "  (no matches)")
    lines := lines.push (dimText "↑↓ navigate · enter select · type to filter · esc cancel")
  | none =>
    let e := u.editor
    let cs := e.chars
    let cur := min e.cursor cs.size
    let atCursor := if cur < cs.size && cs[cur]! != '\n' then plainText cs[cur]!.toString else ""
    let shown := plainText (String.ofList (cs.extract 0 cur).toList) ++ "\x1b[7m" ++
      (if atCursor.isEmpty then " " else atCursor) ++ "\x1b[27m" ++
      plainText (String.ofList (cs.extract (if cur < cs.size && cs[cur]! != '\n' then cur + 1 else cur) cs.size).toList)
    let edLines := (shown.splitOn "\n").toArray.flatMap fun l =>
      if visibleLength l ≤ w then #[l] else wrapText l (w - 1)
    let maxLines := max 5 (u.rows * 3 / 10)
    lines := lines ++ edLines.extract (edLines.size - min edLines.size maxLines) edLines.size
  lines := lines.push (color borderColor (String.ofList (List.replicate w '─')))
  if u.selector.isNone then
    let comps ← completions s u.editor.text
    for ((name, desc), i) in (comps.extract 0 5).zipIdx do
      let mark := if i == u.autocomplete then cyan "→ " else "  "
      lines := lines.push (truncateVisible (mark ++ plainText s!"/{name}" ++ dimText s!"  {plainText desc}") w)
  lines := lines ++ (← footerLines s w u.statuses)
  return lines

/-- Lines as written: split at embedded newlines (so that the redraw count stays right), each
passed through `terminalLine`. -/
def terminalLines (lines : Array String) : Array String :=
  lines.flatMap fun l => (l.splitOn "\n").toArray.map terminalLine

/-- Erase the bottom region and print `block` into the scrollback, then redraw. -/
def Ui.print (ui : Ui) (s : AgentSession) (block : Array String) : IO Unit := ui.atomically do
  let u ← get
  let out ← IO.getStdout
  if u.drawn > 0 then out.putStr ("\r" ++ (if u.drawn > 1 then s!"{esc}{u.drawn - 1}A" else "") ++ s!"{esc}J")
  for l in terminalLines block do out.putStr (l ++ "\n")
  let lines := terminalLines (← bottomLines s u)
  out.putStr ("\n".intercalate lines.toList)
  out.flush
  set { u with drawn := lines.size, lastStatus := false }

def Ui.redraw (ui : Ui) (s : AgentSession) : IO Unit := ui.print s #[]

/-! ## Messages and tools -/

/-- A tool call's one-line header. Every argument is `plainText`, so a command cannot hide or
rewrite part of its own header. -/
def toolHeader (name : String) (args : Json) (home : String) : String :=
  let arg (k : String) := plainText (str args k)
  let path := arg "path"
  let shortPath := if !home.isEmpty && path.startsWith home then "~" ++ (path.drop home.length).toString else path
  match name with
  | "read" =>
    let range := match (args.getObjValAs? Nat "offset").toOption, (args.getObjValAs? Nat "limit").toOption with
      | some o, some l => yellow s!":{o}-{o + l - 1}" | some o, none => yellow s!":{o}" | none, some l => yellow s!":1-{l}" | none, none => ""
    s!"{boldText "read"} {cyan shortPath}{range}"
  | "bash" => boldText s!"$ {((arg "command").replace "\n" " ").replace "\t" " "}" ++
      ((args.getObjValAs? Nat "timeout").toOption.map (dimText s!" (timeout {·}s)")).getD ""
  | "edit" => s!"{boldText "edit"} {cyan shortPath}"
  | "write" => s!"{boldText "write"} {cyan shortPath}"
  | "grep" => s!"{boldText "grep"} {cyan s!"/{arg "pattern"}/"} in {if path.isEmpty then "." else shortPath}"
  | "find" => s!"{boldText "find"} {cyan (arg "pattern")} in {if path.isEmpty then "." else shortPath}"
  | "ls" => s!"{boldText "ls"} {if path.isEmpty then "." else shortPath}"
  | other =>
    let a := plainText args.compress
    s!"{boldText (plainText other)} {dimText (if a.length > 100 then (a.take 97).toString ++ "..." else a)}"

/-- pi's collapsed previews: read shows nothing on success, bash the last 5 lines, write the first
10 lines of content, grep 15, find and ls 20, others 10. -/
def toolBody (name : String) (args : Json) (result : ToolResult) (isError : Bool) (expanded : Bool) : Array String :=
  let text := plainText (contentText result.content)
  let lines := ((text.dropEndWhile (· == '\n')).toString.splitOn "\n").toArray
  let hint (n : Nat) := dimText s!"... ({n} more lines, ctrl+o to expand)"
  let head (n : Nat) := if expanded || lines.size ≤ n then lines else (lines.extract 0 n).push (hint (lines.size - n))
  if isError then (lines.extract 0 (if expanded then lines.size else 10)).map red
  else match name with
  | "read" => if expanded then lines.map dimText else #[]
  | "bash" =>
    if expanded || lines.size ≤ 5 then lines.map dimText
    else #[dimText s!"... ({lines.size - 5} earlier lines, ctrl+o to expand)"] ++ (lines.extract (lines.size - 5) lines.size).map dimText
  | "write" =>
    let content := ((plainText (str args "content")).splitOn "\n").toArray
    if expanded || content.size ≤ 10 then content.map dimText
    else (content.extract 0 10).map dimText |>.push (dimText s!"... ({content.size - 10} more lines, {content.size} total, ctrl+o to expand)")
  | "grep" => (head 15).map dimText
  | "find" | "ls" => (head 20).map dimText
  | "edit" => #[dimText text]
  | _ => (head 10).map dimText

/-- Render events: committed blocks go to scrollback; partial state lives in the bottom region. -/
def handleEvent (ui : Ui) (s : AgentSession) (e : SessionEvent) : IO Unit := do
  let home := (← IO.getEnv "HOME").getD ""
  match e with
  | .agent (.messageStart (.user content _)) =>
    let text := contentText content
    let block := if text.startsWith "<skill name=\"" then #[boldText "[skill] " ++ dimText (plainText ((text.splitOn "\"")[1]?.getD ""))]
      else ((plainText text).splitOn "\n").toArray.map fun l => s!"\x1b[48;5;236m {l} \x1b[49m"
    ui.atomically (modify fun u => { u with queued := (u.queued.1.filter (· != text), u.queued.2.filter (· != text)) })
    ui.print s (#[""] ++ block)
  | .agent (.messageUpdate (.assistant a) _) =>
    let thinking := "\n\n".intercalate (a.content.filterMap fun | .thinking t _ _ => some t | _ => none).toList
    let text := "\n".intercalate (a.content.filterMap fun | .text t => some t | _ => none).toList
    ui.atomically (modify fun u => { u with liveText := text, liveThinking := thinking })
    ui.redraw s
  | .agent (.messageEnd (.assistant a)) =>
    let hide := (← ui.atomically get).hideThinking
    let mut block : Array String := #[]
    for c in a.content do
      match c with
      | .thinking t _ _ => unless t.trimAscii.isEmpty do
          block := block.push ""
          if hide then block := block.push (dimText "\x1b[3mThinking...\x1b[23m")
          else block := block ++ ((plainText t).trimAscii.toString.splitOn "\n").toArray.map (fun l => dimText s!"\x1b[3m{l}\x1b[23m")
      | .text t => unless t.trimAscii.isEmpty do block := block.push "" ++ ((plainText t).trimAscii.toString.splitOn "\n").toArray
      | _ => pure ()
    if a.stopReason == .length then block := block ++ #["", red "Response was truncated before completion."]
    if a.toolCalls.isEmpty then
      if a.stopReason == .aborted then
        let msg := plainText (a.errorMessage.getD "Operation aborted")
        block := block ++ #["", red (if msg == "Request was aborted" then "Operation aborted" else msg)]
      if a.stopReason == .error then block := block ++ #["", red s!"Error: {plainText (a.errorMessage.getD "Unknown error")}"]
    ui.atomically (modify fun u => { u with liveText := "", liveThinking := "" })
    ui.print s block
  | .agent (.toolExecutionStart id name args) =>
    ui.atomically (modify fun u => { u with running := u.running.push (id, toolHeader name args home) })
    ui.redraw s
  | .agent (.toolExecutionEnd id name result isError _) =>
    let u ← ui.atomically get
    let args := (((← s.context.get).messages.toList.reverse.findSome? fun
      | .assistant a => a.content.findSome? fun | .toolCall cid _ args _ => if cid == id then some args else none | _ => none
      | _ => none)).getD (obj [])
    let header := ((u.running.find? (·.1 == id)).map (·.2)).getD (toolHeader name args home)
    ui.atomically (modify fun u => { u with running := u.running.filter (·.1 != id) })
    ui.print s (#["", (if isError then red "✗ " else green "✓ ") ++ header] ++ toolBody name args result isError u.expandTools)
  | .agent .turnStart => ui.atomically (modify fun u => { u with working := true, workingLabel := "Working" }); ui.redraw s
  | .agent (.agentEnd _) => ui.atomically (modify fun u => { u with working := false, running := #[] }); ui.redraw s
  | .compactionStart reason =>
    let label := if reason == "manual" then "Compacting context... (escape to cancel)"
      else if reason == "overflow" then "Context overflow detected, Auto-compacting... (escape to cancel)"
      else "Auto-compacting... (escape to cancel)"
    ui.atomically (modify fun u => { u with working := true, workingLabel := label })
    ui.redraw s
  | .compactionEnd reason result err =>
    ui.atomically (modify fun u => { u with working := false, workingLabel := "Working" })
    match result, err with
    | some r, _ => ui.print s #["", boldText "[compaction]", dimText s!"Compacted from {r.tokensBefore} tokens"]
    -- `/compact` prints the error of a manual compaction itself.
    | none, some m => if reason == "manual" then ui.redraw s else ui.print s #["", red s!"Error: {plainText m}"]
    | none, none => ui.redraw s
  | .autoRetryStart attempt maxAttempts delayMs _ =>
    ui.atomically (modify fun u => { u with workingLabel := s!"Retrying ({attempt}/{maxAttempts}) in {delayMs / 1000}s... (escape to cancel)" })
    ui.redraw s
  | .autoRetryEnd false attempt (some err) => ui.print s #["", red s!"Error: Retry failed after {attempt} attempts: {plainText err}"]
  | .notify msg kind => let msg := plainText msg; ui.print s #["", match kind with
      | "error" => red s!"Error: {msg}" | "warning" => yellow s!"Warning: {msg}" | _ => dimText msg]
  | .status key text => ui.atomically (modify fun u => { u with statuses := (u.statuses.filter (·.1 != key)) ++
      ((text.map fun t => #[(key, t)]).getD #[]) }); ui.redraw s
  | .queueUpdate a b => ui.atomically (modify fun u => { u with queued := (a, b) }); ui.redraw s
  | _ => pure ()

/-! ## Commands -/

def statusLine (ui : Ui) (s : AgentSession) (msg : String) : IO Unit := ui.print s #["", dimText (plainText msg)]
def errorLine (ui : Ui) (s : AgentSession) (msg : String) : IO Unit := ui.print s #["", red s!"Error: {plainText msg}"]

def openSelector (ui : Ui) (s : AgentSession) (sel : Selector) : IO Unit := do
  ui.atomically (modify fun u => { u with selector := some sel })
  ui.redraw s

def modelItems (s : AgentSession) : IO (Array SelectItem) := do
  let auth ← s.auth.get
  let models ← (← s.models.get).filterM fun m => auth.configured m.provider
  let current ← s.model.get
  return models.map fun m =>
    let mark := if current.any (fun c => c.id == m.id && c.provider == m.provider) then " ✓" else ""
    { value := s!"{m.provider}/{m.id}", label := m.id, detail := s!"[{m.provider}]{mark}" }

def sessionInfoBlock (s : AgentSession) : IO (Array String) := do
  let st ← (← s.session.get).get
  let msgs := (← s.context.get).messages
  let count (r : String) := (msgs.filter (·.role == r)).size
  let calls := msgs.foldl (fun n m => match m with | .assistant a => n + a.toolCalls.size | _ => n) 0
  let (i, o, r, w, c) := msgs.foldl (init := ((0 : Nat), (0 : Nat), (0 : Nat), (0 : Nat), (0.0 : Float))) fun acc m => match m, acc with
    | .assistant a, (i, o, r, w, c) => (i + a.usage.input, o + a.usage.output, r + a.usage.cacheRead, w + a.usage.cacheWrite, c + a.usage.cost.total)
    | _, acc => acc
  let file := if st.persist then st.file.getD "In-memory" else "In-memory"
  return #["", boldText "Session Info", ""] ++ ((st.name.map fun n => #[s!"{dimText "Name:"} {plainText n}"]).getD #[]) ++
    #[s!"{dimText "File:"} {plainText file}", s!"{dimText "ID:"} {plainText st.id}", "",
      boldText "Messages", s!"{dimText "Total:"} {msgs.size}", s!"{dimText "User:"} {count "user"}",
      s!"{dimText "Assistant:"} {count "assistant"}", s!"{dimText "Tools:"} {calls} calls, {count "toolResult"} results", "",
      boldText "Tokens", s!"{dimText "Input:"} {i + r + w}", s!"{dimText "Output:"} {o}", s!"{dimText "Total:"} {i + r + w + o}"] ++
    (if c > 0 then #["", boldText "Cost", s!"{dimText "Total:"} ${fixed3 c}"] else #[])

def hotkeysBlock : Array String := #["", boldText "Keyboard Shortcuts", "",
  boldText "Navigation", "  ↑/↓            Move cursor / browse history", "  Alt+←/Alt+→    Move by word",
  "  Home/Ctrl+A    Start of line", "  End/Ctrl+E     End of line", "",
  boldText "Editing", "  Enter          Send message", "  Ctrl+J         New line", "  Ctrl+W         Delete word backwards",
  "  Ctrl+U         Delete to start of line", "  Ctrl+K         Delete to end of line", "",
  boldText "Other", "  Tab            Accept autocomplete", "  Escape         Cancel autocomplete / abort the run or a compaction",
  "  Ctrl+C         Clear editor (first) / exit (second)", "  Ctrl+D         Exit (when editor is empty)",
  "  Shift+Tab      Cycle thinking level", "  Ctrl+P         Cycle models", "  Ctrl+L         Open model selector",
  "  Ctrl+O         Toggle tool output expansion", "  Ctrl+T         Toggle thinking block visibility",
  "  Alt+Enter      Queue follow-up message", "  Alt+Up         Restore queued messages",
  "  /              Slash commands", "  !              Run bash command", "  !!             Run bash command (excluded from context)"]

/-- Run a prompt on the agent task, reporting failures in the chat. -/
def startPrompt (ui : Ui) (s : AgentSession) (text : String) (behavior : Option String := none) : IO Unit := do
  discard <| IO.asTask (prio := .dedicated) do
    try s.prompt text (behavior := behavior) catch e => errorLine ui s (toString e)

def runUserBash (ui : Ui) (s : AgentSession) (command : String) (exclude : Bool) : IO Unit := do
  let r ← try (bashTool s.cfg.cwd s.cfg.credentials.childEnv).execute "user-bash" (obj [("command", toJson command)]) (← IO.mkRef false) fun _ => pure ()
    catch e => pure { content := #[.text (toString e)], isError := true }
  let output := contentText r.content
  s.recordBashResult command output (if r.isError then 1 else 0) exclude
  let lines := ((plainText output).splitOn "\n").toArray
  ui.print s (#["", color (if exclude then 90 else 35) (String.ofList (List.replicate 20 '─')), boldText s!"$ {plainText command}"] ++
    (lines.extract (lines.size - min lines.size 20) lines.size).map dimText)

/-- Built-in slash commands; returns false to send the text as a prompt. -/
def runCommand (ui : Ui) (s : AgentSession) (text : String) : IO Bool := do
  let name := String.ofList ((text.drop 1).toString.toList.takeWhile (· != ' '))
  let arg := ((text.drop (name.length + 1)).toString.trimAscii).toString
  match name with
  | "quit" => ui.atomically (modify ({ · with quit := true })); return true
  | "model" =>
    if arg.isEmpty then
      openSelector ui s { title := "Select model", items := ← modelItems s, onPick := fun v => do
        if let some m := (← s.models.get).find? (fun m => s!"{m.provider}/{m.id}" == v) then
          s.setModel m
          statusLine ui s s!"Model: {m.id}" }
    else
      let auth ← s.auth.get
      let models ← (← s.models.get).filterM fun m => auth.configured m.provider
      match models.find? (fun m => s!"{m.provider}/{m.id}" == arg || m.id == arg) with
      | some m => s.setModel m; statusLine ui s s!"Model: {m.id}"
      | none => openSelector ui s { title := "Select model", items := ← modelItems s, filter := arg, onPick := fun v => do
          if let some m := (← s.models.get).find? (fun m => s!"{m.provider}/{m.id}" == v) then
            s.setModel m; statusLine ui s s!"Model: {m.id}" }
    return true
  | "thinking" =>
    let levels := ((← s.model.get).map (·.supportedThinkingLevels)).getD ["off"]
    if arg.isEmpty then
      let items := levels.toArray.map fun l => ({ value := l, label := l } : SelectItem)
      openSelector ui s {
        title := "Thinking level", items
        onPick := fun l => do s.setThinking l; statusLine ui s s!"Thinking level: {l}" }
    else match levels.find? (·.toLower == arg.toLower) with
      | some l => s.setThinking l; statusLine ui s s!"Thinking level: {l}"
      | none => errorLine ui s s!"Unknown thinking level \"{arg}\". Available levels: {", ".intercalate levels}."
    return true
  | "new" => s.newSession; ui.print s #["", cyan "✓ New session started"]; return true
  | "compact" =>
    -- Begun here when nothing is running, so that a prompt typed next is refused.
    let claimed ← s.tryBeginManualCompaction
    discard <| IO.asTask (prio := .dedicated) do
      try discard <| s.compact (if arg.isEmpty then none else some arg) "manual" claimed (aborted := true)
      catch e => errorLine ui s (toString e)
      -- A message typed while the run was stopping is sent now.
      s.deliverQueued
    return true
  | "session" => ui.print s (← sessionInfoBlock s); return true
  | "hotkeys" => ui.print s hotkeysBlock; return true
  | "name" =>
    let st ← (← s.session.get).get
    if arg.isEmpty then
      match st.name with
      | some n => statusLine ui s s!"Session name: {n}"
      | none => ui.print s #["", yellow "Warning: Usage: /name <name>"]
    else
      discard <| (← s.session.get).appendSessionInfo arg
      statusLine ui s s!"Session name set: {arg}"
    return true
  | "copy" =>
    let last := (← s.context.get).messages.toList.reverse.findSome? fun | .assistant a => some (contentText a.content) | _ => none
    match last with
    | some t =>
      let child ← IO.Process.spawn { cmd := "pbcopy", stdin := .piped }
      let (stdin, child) ← child.takeStdin
      stdin.putStr t; stdin.flush
      let _ := stdin
      discard <| child.wait
      statusLine ui s "Copied last agent message to clipboard"
    | none => errorLine ui s "No agent messages to copy yet."
    return true
  | "export" =>
    let st ← (← s.session.get).get
    let target := if arg.isEmpty then s!"{s.cfg.cwd}/lean-agent-session-{st.id}.jsonl" else arg
    try
      IO.FS.writeFile target (String.join ((#[st.header] ++ st.entries.map (·.json)).toList.map (·.compress ++ "\n")))
      statusLine ui s s!"Session exported to: {target}"
    catch e => errorLine ui s s!"Failed to export session: {e}"
    return true
  | "resume" =>
    let infos ← listSessions (some s.cfg.cwd) s.cfg.sessionDir
    let now ← nowMs
    let items := infos.map fun i => ({
      value := i.path, label := (i.name.getD i.firstMessage).replace "\n" " "
      detail := s!"{i.messageCount} {formatAge now i.modified}" } : SelectItem)
    openSelector ui s {
      title := "Resume Session (Current Folder)", items
      onPick := fun path => do s.switchSession path; statusLine ui s "Resumed session" }
    return true
  | "fork" | "tree" =>
    let st ← (← s.session.get).get
    let items := st.entries.filterMap fun e => e.message?.bind fun m =>
      if str m "role" != "user" then none else
        let t := String.join (((m.getObjValAs? (Array Json) "content").toOption.getD #[]).filterMap (·.getObjValAs? String "text" |>.toOption)).toList
        if t.isEmpty then none else some ({ value := e.id, label := (t.replace "\n" " "), detail := e.timestamp.take 16 |>.toString } : SelectItem)
    if items.isEmpty then statusLine ui s "No messages to fork from"; return true
    if name == "fork" then
      openSelector ui s { title := "Fork from message", items := items.reverse, onPick := fun id => do
        let text ← s.fork id true
        ui.atomically (modify fun u => { u with editor := { u.editor with text := text.getD "", cursor := (text.getD "").length } })
        statusLine ui s "Forked to new session" }
    else
      openSelector ui s { title := "Navigate to message", items := items.reverse, onPick := fun id => do
        let st ← (← s.session.get).get
        let parent := (st.entries.find? (·.id == id)).bind (·.parentId)
        s.navigate parent
        let text := ((items.find? (·.value == id)).map (·.label)).getD ""
        ui.atomically (modify fun u => { u with editor := { u.editor with text, cursor := text.length } })
        statusLine ui s "Navigated to selected message" }
    return true
  | "clone" =>
    match (← (← s.session.get).get).leaf with
    | some leaf => discard <| s.fork leaf false; statusLine ui s "Cloned to new session"
    | none => statusLine ui s "Nothing to clone yet"
    return true
  | "reload" =>
    ui.print s #["", yellow "Warning: /reload is not ported; restart lean-agent to pick up changed extensions, skills, prompts, and context files."]
    return true
  | _ => return false

/-! ## Input handling -/

def submit (ui : Ui) (s : AgentSession) (followUp : Bool) : IO Unit := do
  let text := (← ui.atomically get).editor.text.trimAscii.toString
  if text.isEmpty then return
  ui.atomically (modify fun u => { u with editor := (u.editor.remember text).clear, autocomplete := 0 })
  if text.startsWith "!" && text.length > 1 then
    let exclude := text.startsWith "!!"
    let cmd := (text.drop (if exclude then 2 else 1)).toString.trimAscii.toString
    unless cmd.isEmpty do
      discard <| IO.asTask (prio := .dedicated) (runUserBash ui s cmd exclude)
      return
  if text.startsWith "/" then
    if ← runCommand ui s text then ui.redraw s; return
  if ← s.streaming.get then
    startPrompt ui s text (some (if followUp then "followUp" else "steer"))
  else startPrompt ui s text
  ui.redraw s

def handleSelectorKey (ui : Ui) (s : AgentSession) (sel : Selector) (k : Key) : IO Unit := do
  let close := ui.atomically (modify ({ · with selector := none }))
  let update (f : Selector → Selector) := ui.atomically (modify fun u => { u with selector := u.selector.map f })
  match k with
  | .escape | .ctrl 'c' => close; sel.onCancel
  | .up => update fun x => { x with selected := x.selected - 1 }
  | .down => update fun x => { x with selected := min (x.selected + 1) (x.visible.size - 1) }
  | .enter =>
    close
    if let some item := sel.visible[sel.selected]? then
      try sel.onPick item.value catch e => errorLine ui s (toString e)
  | .backspace => update fun x => { x with filter := (x.filter.dropEnd 1).toString, selected := 0 }
  | .char c => update fun x => { x with filter := x.filter.push c, selected := 0 }
  | _ => pure ()
  ui.redraw s

def handleKey (ui : Ui) (s : AgentSession) (k : Key) : IO Unit := do
  let u ← ui.atomically get
  if let some sel := u.selector then return ← handleSelectorKey ui s sel k
  let edit (f : Editor → Editor) := ui.atomically (modify fun u => { u with editor := f u.editor, autocomplete := 0 })
  let comps ← completions s u.editor.text
  match k with
  | .enter =>
    if let some (name, _) := comps[u.autocomplete]? then
      if u.editor.text != s!"/{name}" then
        edit fun e => { e with text := s!"/{name}", cursor := name.length + 1 }
    let e := (← ui.atomically get).editor
    let cs := e.chars
    if e.cursor > 0 && cs[e.cursor - 1]? == some '\\' then
      edit fun e => (e.deleteRange (e.cursor - 1) e.cursor).insert "\n"
    else submit ui s false
  | .altEnter => submit ui s true
  | .newline => edit (·.insert "\n")
  | .tab =>
    if let some (name, _) := comps[u.autocomplete]? then edit fun e => { e with text := s!"/{name} ", cursor := name.length + 2 }
  | .up => if comps.isEmpty then edit (·.historyUp) else ui.atomically (modify fun u => { u with autocomplete := u.autocomplete - 1 })
  | .down => if comps.isEmpty then edit (·.historyDown) else
      ui.atomically (modify fun u => { u with autocomplete := min (u.autocomplete + 1) (min comps.size 5 - 1) })
  | .left => edit fun e => { e with cursor := e.cursor - 1 }
  | .right => edit fun e => { e with cursor := min (e.cursor + 1) e.chars.size }
  | .ctrl 'b' => edit fun e => { e with cursor := e.cursor - 1 }
  | .ctrl 'f' => edit fun e => { e with cursor := min (e.cursor + 1) e.chars.size }
  | .wordLeft => edit fun e => { e with cursor := e.wordLeft }
  | .wordRight => edit fun e => { e with cursor := e.wordRight }
  | .home | .ctrl 'a' => edit fun e => { e with cursor := e.lineStart }
  | .«end» | .ctrl 'e' => edit fun e => { e with cursor := e.lineEnd }
  | .backspace => edit fun e => if e.cursor == 0 then e else e.deleteRange (e.cursor - 1) e.cursor
  | .delete => edit fun e => if e.cursor ≥ e.chars.size then e else e.deleteRange e.cursor (e.cursor + 1)
  | .ctrl 'w' => edit fun e => e.deleteRange e.wordLeft e.cursor
  | .ctrl 'u' => edit fun e => e.deleteRange e.lineStart e.cursor
  | .ctrl 'k' => edit fun e => let stop := e.lineEnd
      if stop == e.cursor && stop < e.chars.size then e.deleteRange e.cursor (e.cursor + 1) else e.deleteRange e.cursor stop
  -- Pasted control sequences are dropped, so that the editor shows what will be sent.
  | .paste t => edit (·.insert (plainText (t.replace "\r\n" "\n" |>.replace "\r" "\n")))
  | .char c => edit (·.insert c.toString)
  | .ctrl 'c' =>
    let now ← IO.monoMsNow
    if now - u.lastCtrlC < 500 then ui.atomically (modify ({ · with quit := true }))
    else ui.atomically (modify fun u => { u with editor := u.editor.clear, lastCtrlC := now })
  | .ctrl 'd' =>
    if u.editor.text.isEmpty then ui.atomically (modify ({ · with quit := true }))
    else edit fun e => if e.cursor ≥ e.chars.size then e else e.deleteRange e.cursor (e.cursor + 1)
  | .escape =>
    if !comps.isEmpty then edit (·.clear)
    else if (← s.streaming.get) || (← s.compacting) then
      let (steer, follow) ← s.queueTexts
      let restored := "\n\n".intercalate ((steer ++ follow).toList ++ (if u.editor.text.isEmpty then [] else [u.editor.text]))
      s.abort
      unless restored.isEmpty do edit fun e => { e with text := restored, cursor := restored.length }
    else if u.editor.text.startsWith "!" then edit (·.clear)
  | .altUp =>
    let (steer, follow) ← s.queueTexts
    let all := steer ++ follow
    if all.isEmpty then statusLine ui s "No queued messages to restore"
    else
      s.steering.set #[]; s.followUps.set #[]
      s.emit (.queueUpdate #[] #[])
      let text := "\n\n".intercalate ((all.toList) ++ (if u.editor.text.isEmpty then [] else [u.editor.text]))
      edit fun e => { e with text, cursor := text.length }
      statusLine ui s s!"Restored {all.size} queued message{if all.size > 1 then "s" else ""} to editor"
  | .shiftTab =>
    match ← s.model.get with
    | some m =>
      if !m.reasoning then statusLine ui s "Current model does not support thinking"
      else
        let levels := m.supportedThinkingLevels
        let next := levels[((levels.idxOf? (← s.thinking.get)).map (· + 1)).getD 0 % levels.length]!
        s.setThinking next
        statusLine ui s s!"Thinking level: {next}"
    | none => pure ()
  | .ctrl 'p' =>
    let items ← modelItems s
    if items.size ≤ 1 then statusLine ui s "Only one model available"
    else
      let current ← s.model.get
      let idx := (items.findIdx? fun i => current.any fun m => i.value == s!"{m.provider}/{m.id}").getD 0
      let next := items[(idx + 1) % items.size]!
      if let some m := (← s.models.get).find? (fun m => s!"{m.provider}/{m.id}" == next.value) then
        s.setModel m
        let t ← s.thinking.get
        statusLine ui s s!"Switched to {if m.name.isEmpty then m.id else m.name}{if m.reasoning && t != "off" then s!" (thinking: {t})" else ""}"
  | .ctrl 'l' => discard <| runCommand ui s "/model"
  | .ctrl 'o' =>
    ui.atomically (modify fun u => { u with expandTools := !u.expandTools })
    statusLine ui s s!"Tool output: {if (← ui.atomically get).expandTools then "expanded" else "collapsed"}"
  | .ctrl 't' =>
    ui.atomically (modify fun u => { u with hideThinking := !u.hideThinking })
    let hidden := (← ui.atomically get).hideThinking
    saveGlobalSettings [("hideThinkingBlock", toJson hidden)]
    statusLine ui s s!"Thinking blocks: {if hidden then "hidden" else "visible"}"
  | _ => pure ()
  ui.redraw s

/-! ## Main loop -/

def startupHeader (s : AgentSession) (extensions : Array String) : Array String :=
  let hints := dimText "escape" ++ " interrupt · " ++ dimText "ctrl+c/ctrl+d" ++ " clear/exit · " ++ dimText "/" ++ " commands · " ++
    dimText "!" ++ " bash · " ++ dimText "alt+enter" ++ " follow-up"
  let section_ (title : String) (names : Array String) : Array String :=
    if names.isEmpty then #[] else #[cyan s!"[{title}]", dimText (plainText ("  " ++ ", ".intercalate names.toList)), ""]
  #["", boldText "lean-agent" ++ dimText s!" v{leanAgentVersion}", hints, ""] ++
    section_ "Context" (s.cfg.contextFiles.map (·.1)) ++ section_ "Skills" (s.cfg.skills.map (·.name) |>.qsort (· < ·)) ++
    section_ "Prompts" (s.cfg.templates.map (fun t => s!"/{t.name}")) ++ section_ "Extensions" extensions

/-- Run the TUI until the user quits. -/
partial def runTui (s : AgentSession) (initial : Array String) (extensionNames : Array String) (resume := false) :
    IO Unit := do
  let (rows, cols) ← terminalSize
  let saved ← setRawMode
  let out ← IO.getStdout
  out.putStr "\x1b[?25l\x1b[?2004h"
  let st ← (← s.session.get).get
  let history := (st.entries.filterMap fun e => e.message?.bind fun m =>
    if str m "role" == "user" then some (String.join (((m.getObjValAs? (Array Json) "content").toOption.getD #[]).filterMap
      (·.getObjValAs? String "text" |>.toOption)).toList) else none).reverse
  let editor : Editor := { history := history.extract 0 100 }
  let hideThinking := s.cfg.settings.bool "hideThinkingBlock" false
  let ui : Ui ← Std.Mutex.new { width := cols, rows, editor, hideThinking }
  s.subscribe (handleEvent ui s)
  -- Extension dialogs become selectors.
  s.ui.set fun req => do
    let method := str req "method"
    let p ← IO.Promise.new
    let title := str req "title"
    let cancel := p.resolve (obj [("cancelled", toJson true)])
    match method with
    | "select" =>
      let options := (req.getObjValAs? (Array String) "options").toOption.getD #[]
      let items := options.map fun o => ({ value := o, label := o } : SelectItem)
      openSelector ui s { title, items, onPick := fun v => p.resolve (obj [("value", toJson v)]), onCancel := cancel }
    | "confirm" =>
      let items : Array SelectItem := #[{ value := "yes", label := "Yes" }, { value := "no", label := "No" }]
      openSelector ui s {
        title := s!"{title}: {str req "message"}", items, onCancel := cancel
        onPick := fun v => p.resolve (obj [("confirmed", toJson (v == "yes"))]) }
    | _ => p.resolve (obj [("cancelled", toJson true)])
    return ((← IO.wait p.result?).getD (obj [("cancelled", toJson true)]))
  ui.print s (startupHeader s extensionNames)
  for m in initial do startPrompt ui s m
  if resume then discard <| runCommand ui s "/resume"
  -- Read stdin bytes on their own thread.
  let input ← IO.mkRef (#[] : Array Char)
  let lastByte ← IO.mkRef (0 : Nat)
  let stdin ← IO.getStdin
  let pendingBytes ← IO.mkRef ByteArray.empty
  discard <| IO.asTask (prio := .dedicated) do
    repeat
      let b ← stdin.read 1
      if b.isEmpty then break
      let bytes := (← pendingBytes.get) ++ b
      match String.fromUTF8? bytes with
      | some str =>
        pendingBytes.set .empty
        input.modify (· ++ str.toList.toArray)
        lastByte.set (← IO.monoMsNow)
      | none => if bytes.size ≥ 4 then pendingBytes.set .empty else pendingBytes.set bytes
  let mut lastSpin := 0
  let mut lastSize := 0
  repeat
    if (← ui.atomically get).quit then break
    let now ← IO.monoMsNow
    let buf ← input.get
    if !buf.isEmpty then
      let timedOut := now - (← lastByte.get) > 30
      let mut rest := buf.toList
      let mut keys : Array Key := #[]
      repeat
        match parseKey rest timedOut with
        | some (k, r) => keys := keys.push k; rest := r
        | none => break
      input.modify fun cur => (rest.toArray ++ cur.extract buf.size cur.size)
      for k in keys do handleKey ui s k
    if (← ui.atomically get).working && now - lastSpin > 80 then
      lastSpin := now
      ui.atomically (modify fun u => { u with spinner := u.spinner + 1 })
      ui.redraw s
    if now - lastSize > 1000 then
      lastSize := now
      let (r, c) ← terminalSize
      let u ← ui.atomically get
      if r != u.rows || c != u.width then
        ui.atomically (modify fun u => { u with rows := r, width := c })
        ui.redraw s
    IO.sleep 10
  s.abort
  let u ← ui.atomically get
  if u.drawn > 0 then out.putStr ("\r" ++ (if u.drawn > 1 then s!"{esc}{u.drawn - 1}A" else "") ++ s!"{esc}J")
  out.putStr "\x1b[?25h\x1b[?2004l"
  restoreMode saved
  let st ← (← s.session.get).get
  if st.persist && st.flushed then
    out.putStrLn (dimText "To resume this session:")
    out.putStrLn s!"  lean-agent --session {plainText st.id}"
  out.flush

end LeanAgent
