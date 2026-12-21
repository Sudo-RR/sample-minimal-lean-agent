-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent

/-! Output truncation for the `read` and `bash` tools: `LeanAgent.truncateHead` and `LeanAgent.truncateTail`
(`LeanAgent/Tools.lean`). `truncateHead` keeps whole lines from the start of a text and `truncateTail`
whole lines from its end, within a line limit and a byte limit. When the last line alone is over
the byte limit, `truncateTail` keeps that line's longest character suffix within the limit
(`LeanAgent.tailWithinBytes`), so its result is always within `maxBytes` and never splits a character
(`truncateTail_content_size_le`, `truncateTail_outputBytes_le`). -/
namespace LeanAgentProofs
open LeanAgent

namespace Truncation

/-! ## Loop reasoning -/

/-- An invariant for a `for ... in` loop over a list in `Id` that may `break` (`done`). -/
theorem forIn_id_inv {α β : Type} (P : List α → β → Prop) (Q : β → Prop)
    (f : α → β → Id (ForInStep β))
    (hyield : ∀ a rest s s', P (a :: rest) s → f a s = .yield s' → P rest s')
    (hdone : ∀ a rest s s', P (a :: rest) s → f a s = .done s' → Q s')
    (hnil : ∀ s, P [] s → Q s) :
    ∀ (l : List α) (b : β), P l b → Q (forIn l b f) := by
  intro l
  induction l with
  | nil => intro b h; exact hnil b h
  | cons a rest ih =>
    intro b h
    rw [List.forIn_cons]
    cases hf : f a b with
    | done s' => exact hdone a rest b s' h hf
    | yield s' => exact ih s' (hyield a rest b s' h hf)

/-! ## Byte sizes of joined lines -/

theorem utf8ByteSize_intercalate_append (l : List String) (x : String) :
    ("\n".intercalate (l ++ [x])).utf8ByteSize =
      ("\n".intercalate l).utf8ByteSize + x.utf8ByteSize + (if l = [] then 0 else 1) := by
  by_cases h : l = []
  · subst h; simp
  · rw [String.intercalate_append_of_ne_nil h (by simp)]
    simp [String.utf8ByteSize_append, h]
    have : "\n".utf8ByteSize = 1 := by decide
    omega

theorem utf8ByteSize_intercalate_cons (x : String) (l : List String) :
    ("\n".intercalate (x :: l)).utf8ByteSize =
      ("\n".intercalate l).utf8ByteSize + x.utf8ByteSize + (if l = [] then 0 else 1) := by
  by_cases h : l = []
  · subst h; simp
  · rw [String.intercalate_cons_of_ne_nil h]
    simp [String.utf8ByteSize_append, h]
    have : "\n".utf8ByteSize = 1 := by decide
    omega

end Truncation
open Truncation

/-! ## `truncateHead` -/

namespace Truncation

/-- Loop invariant of `truncateHead`; `rest` is the lines not yet visited. -/
def headInv (lines : List String) (maxLines maxBytes : Nat) (rest : List String)
    (s : MProd String (MProd Nat (Array String))) : Prop :=
  s.2.2.toList ++ rest = lines ∧ s.1 = "" ∧ s.2.2.size ≤ maxLines ∧ s.2.1 ≤ maxBytes ∧
    s.2.1 = ("\n".intercalate s.2.2.toList).utf8ByteSize

/-- What holds when the `truncateHead` loop exits (`s.1` is the `truncatedBy` reason). -/
def headPost (lines : List String) (maxLines maxBytes : Nat)
    (s : MProd String (MProd Nat (Array String))) : Prop :=
  s.2.2.toList <+: lines ∧ s.2.2.size ≤ maxLines ∧ s.2.1 ≤ maxBytes ∧
    s.2.1 = ("\n".intercalate s.2.2.toList).utf8ByteSize ∧ (s.1 = "" → s.2.2.toList = lines)

end Truncation
open Truncation

/-- `truncateHead` keeps at most `maxLines` lines and `maxBytes` bytes, the kept text is the
first `outputLines` lines of the input, `outputBytes` is the kept text's real byte size, and an
untruncated result keeps every line. -/
theorem truncateHead_spec (text : String) (maxLines maxBytes : Nat) :
    let t := truncateHead text maxLines maxBytes
    t.outputLines ≤ maxLines ∧ t.outputBytes ≤ maxBytes ∧
    t.content = "\n".intercalate ((text.splitOn "\n").take t.outputLines) ∧
    t.outputBytes = t.content.utf8ByteSize ∧
    (t.truncated = false → t.outputLines = (text.splitOn "\n").length) := by
  intro t
  unfold t truncateHead
  simp only [pure_bind, bind_pure_comp]
  generalize hR : (forIn (text.splitOn "\n") _ _ : Id _) = R
  have hQ : headPost (text.splitOn "\n") maxLines maxBytes R := by
    subst hR
    refine forIn_id_inv (headInv (text.splitOn "\n") maxLines maxBytes) _ _ ?_ ?_ ?_ _ _ ?_
    · intro a rest s s' hP hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP
      generalize hc : (if s.2.2.isEmpty = true then 0 else 1) = c at hf
      by_cases c1 : s.2.2.size ≥ maxLines
      · simp [c1, pure] at hf
      · by_cases c2 : s.2.1 + (a.utf8ByteSize + c) > maxBytes
        · simp [c1, c2, pure] at hf
        · simp only [c1, c2, if_false, Functor.map] at hf
          cases hf
          refine ⟨by simpa using h1, h2, by simp; omega, by show _ + _ ≤ _; omega, ?_⟩
          simp only [Array.toList_push, utf8ByteSize_intercalate_append, ← h5]
          have : (s.2.2.isEmpty = true) ↔ s.2.2.toList = [] := by simp [Array.isEmpty_iff]
          by_cases he : s.2.2.toList = [] <;> simp [he, this] at hc ⊢ <;> omega
    · intro a rest s s' hP hf
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP
      generalize hc : (if s.2.2.isEmpty = true then 0 else 1) = c at hf
      have hpre : s.2.2.toList <+: text.splitOn "\n" := ⟨_, h1⟩
      by_cases c1 : s.2.2.size ≥ maxLines
      · simp only [c1, if_true, pure] at hf
        cases hf
        exact ⟨hpre, h3, h4, h5, by simp⟩
      · by_cases c2 : s.2.1 + (a.utf8ByteSize + c) > maxBytes
        · simp only [c1, c2, if_true, if_false, pure] at hf
          cases hf
          exact ⟨hpre, h3, h4, h5, by simp⟩
        · simp only [c1, c2, if_false, Functor.map] at hf
          cases hf
    · intro s hP
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP
      simp at h1
      exact ⟨by simp [h1], h3, h4, h5, fun _ => h1⟩
    · simp [headInv]
  clear hR
  obtain ⟨p1, p2, p3, p4, p5⟩ := hQ
  have htake : R.2.2.toList = (text.splitOn "\n").take R.2.2.size := by
    obtain ⟨u, hu⟩ := p1
    rw [← hu]; simp
  have hloop : R.2.2.size ≤ maxLines ∧ R.2.1 ≤ maxBytes ∧
      "\n".intercalate R.2.2.toList = "\n".intercalate ((text.splitOn "\n").take R.2.2.size) ∧
      R.2.1 = ("\n".intercalate R.2.2.toList).utf8ByteSize ∧
      ((!R.1.isEmpty) = false → R.2.2.size = (text.splitOn "\n").length) := by
    refine ⟨p2, p3, by rw [← htake], p4, fun h => ?_⟩
    have : R.1 = "" := by simpa using h
    rw [← Array.length_toList, p5 this]
  split
  · split
    · simp
    · exact hloop
  · exact hloop

/-- The text `truncateHead` returns is never larger than `maxBytes`. -/
theorem truncateHead_content_size_le (text : String) (maxLines maxBytes : Nat) :
    (truncateHead text maxLines maxBytes).content.utf8ByteSize ≤ maxBytes := by
  obtain ⟨_, h2, _, h4, _⟩ := truncateHead_spec text maxLines maxBytes
  omega

/-! ## `truncateTail` -/

/-! ### Cutting one line to a byte limit -/

namespace Truncation

/-- Byte size of a list of characters. -/
def bytesOf (l : List Char) : Nat := (l.map Char.utf8Size).sum

theorem utf8ByteSize_ofList (l : List Char) : (String.ofList l).utf8ByteSize = bytesOf l := by
  induction l with
  | nil => simp [String.ofList_nil, bytesOf]
  | cons c l ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, ih]
    simp [bytesOf]

theorem utf8ByteSize_eq_bytesOf (s : String) : s.utf8ByteSize = bytesOf s.toList := by
  conv => lhs; rw [← String.ofList_toList (s := s)]
  exact utf8ByteSize_ofList _

theorem go_spec (m : Nat) (cs : List Char) (size : Nat) (h : size = bytesOf cs) :
    ∃ k, tailWithinBytes.go m cs size = cs.drop k ∧ bytesOf (cs.drop k) ≤ m ∧
      (0 < k → m < bytesOf (cs.drop (k - 1))) := by
  induction cs generalizing size with
  | nil => exact ⟨0, by simp [tailWithinBytes.go], by simp [bytesOf], by simp⟩
  | cons c cs ih =>
    by_cases hs : size ≤ m
    · refine ⟨0, by simp [tailWithinBytes.go, hs], by simpa [← h] using hs, by simp⟩
    · have h' : size - c.utf8Size = bytesOf cs := by simp [bytesOf] at h ⊢; omega
      obtain ⟨k, hk, hb, hmax⟩ := ih _ h'
      refine ⟨k + 1, by simp [tailWithinBytes.go, hs, hk], by simpa using hb, fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp only [Nat.add_sub_cancel, List.drop_zero]; omega
      · have := hmax hpos
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, List.drop_succ_cons]
        exact this

end Truncation
open Truncation

/-- `tailWithinBytes` never returns more than `maxBytes` bytes. -/
theorem tailWithinBytes_size_le (s : String) (maxBytes : Nat) :
    (tailWithinBytes s maxBytes).utf8ByteSize ≤ maxBytes := by
  obtain ⟨k, hk, hb, _⟩ := go_spec maxBytes s.toList s.utf8ByteSize (utf8ByteSize_eq_bytesOf s)
  rw [tailWithinBytes, hk, utf8ByteSize_ofList]
  exact hb

/-- `tailWithinBytes` returns a suffix of the characters of `s` (so no character is split or
replaced), and the longest one within `maxBytes`: keeping one more character would exceed it. -/
theorem tailWithinBytes_suffix (s : String) (maxBytes : Nat) :
    ∃ k, (tailWithinBytes s maxBytes).toList = s.toList.drop k ∧
      (0 < k → maxBytes < (String.ofList (s.toList.drop (k - 1))).utf8ByteSize) := by
  obtain ⟨k, hk, _, hmax⟩ := go_spec maxBytes s.toList s.utf8ByteSize (utf8ByteSize_eq_bytesOf s)
  refine ⟨k, by rw [tailWithinBytes, hk, String.toList_ofList], fun hpos => ?_⟩
  rw [utf8ByteSize_ofList]
  exact hmax hpos

/-- A string already within `maxBytes` is kept whole. -/
theorem tailWithinBytes_of_le (s : String) (maxBytes : Nat) (h : s.utf8ByteSize ≤ maxBytes) :
    tailWithinBytes s maxBytes = s := by
  unfold tailWithinBytes
  cases hs : s.toList with
  | nil =>
    simp only [tailWithinBytes.go]
    rw [← String.toList_inj, String.toList_ofList, hs]
  | cons c cs =>
    simp only [tailWithinBytes.go, h, if_true]
    rw [← hs, String.ofList_toList]

/-! ### Whole lines -/

/-- The lines `truncateTail` works on: `text.splitOn "\n"`, minus one trailing empty line (left by
a final newline) when there is more than one line. -/
def tailLines (text : String) : List String :=
  let ls := text.splitOn "\n"
  if ls.length > 1 ∧ ls.getLast? = some "" then ls.dropLast else ls

namespace Truncation

theorem tailLines_eq (text : String) :
    (if (decide ((text.splitOn "\n").toArray.size > 1) && (text.splitOn "\n").toArray.back? == some "") = true
      then (text.splitOn "\n").toArray.pop else (text.splitOn "\n").toArray).toList = tailLines text := by
  simp only [tailLines]
  split <;> rename_i h <;> simp at h <;> simp [h]
  intro a b; exact absurd b (h a)

end Truncation
open Truncation

namespace Truncation

/-- `truncateTail`'s loop state: early result, `truncatedBy`, bytes, kept lines. -/
abbrev TailState := MProd (Option LeanAgent.Truncation) (MProd String (MProd Nat (List String)))

def tailInv (L : List String) (maxLines maxBytes : Nat) (rest : List String) (s : TailState) : Prop :=
  s.1 = none ∧ s.2.1 = "" ∧ rest.reverse ++ s.2.2.2 = L ∧ s.2.2.2.length ≤ maxLines ∧
    s.2.2.1 ≤ maxBytes ∧ s.2.2.1 = ("\n".intercalate s.2.2.2).utf8ByteSize

def tailPost (L : List String) (maxLines maxBytes : Nat) (s : TailState) : Prop :=
  (s.1 = none → s.2.2.2 <:+ L ∧ s.2.2.2.length ≤ maxLines ∧ s.2.2.1 ≤ maxBytes ∧
      s.2.2.1 = ("\n".intercalate s.2.2.2).utf8ByteSize ∧ (s.2.1 = "" → s.2.2.2 = L)) ∧
  (∀ tr, s.1 = some tr → ∃ line, L.getLast? = some line ∧ maxBytes < line.utf8ByteSize ∧
      tr = { content := tailWithinBytes line maxBytes, truncated := true, truncatedBy := "bytes",
             outputLines := 1, outputBytes := (tailWithinBytes line maxBytes).utf8ByteSize,
             lastLinePartial := true })

end Truncation
open Truncation

/-- `truncateTail`: `outputBytes` is the returned text's real byte size. Unless the last line alone
is over the byte limit (`lastLinePartial`), the result keeps at most `maxLines` lines and
`maxBytes` bytes, the text is the last `outputLines` lines of `tailLines text`, and an untruncated
result keeps every line. When the last line alone is over the limit, the text is that line's
longest character suffix within `maxBytes` (`tailWithinBytes`). -/
theorem truncateTail_spec (text : String) (maxLines maxBytes : Nat) :
    let t := truncateTail text maxLines maxBytes
    let L := tailLines text
    t.outputBytes = t.content.utf8ByteSize ∧
    (t.lastLinePartial = false →
      t.outputLines ≤ maxLines ∧ t.outputBytes ≤ maxBytes ∧
      t.content = "\n".intercalate (L.drop (L.length - t.outputLines)) ∧
      (t.truncated = false → t.outputLines = L.length)) ∧
    (t.lastLinePartial = true →
      t.truncated = true ∧ t.outputLines = 1 ∧
      ∃ line, L.getLast? = some line ∧ maxBytes < line.utf8ByteSize ∧
        t.content = tailWithinBytes line maxBytes) := by
  intro t L
  unfold t truncateTail
  simp only [pure_bind, bind_pure_comp]
  rw [← Array.forIn_toList, Array.toList_reverse, tailLines_eq]
  generalize hR : (forIn (tailLines text).reverse _ _ : Id _) = R
  have hQ : tailPost L maxLines maxBytes R := by
    subst hR
    refine forIn_id_inv (tailInv L maxLines maxBytes) _ _ ?_ ?_ ?_ _ _ ?_
    · intro a rest s s' hP hf
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hP
      generalize hc : (if s.2.2.2.isEmpty = true then 0 else 1) = c at hf
      by_cases c1 : s.2.2.2.length ≥ maxLines
      · simp only [c1, if_true, pure] at hf
        cases hf
      · by_cases c2 : s.2.2.1 + (a.utf8ByteSize + c) > maxBytes
        · simp only [c1, c2, if_true, if_false, pure] at hf
          split at hf <;> cases hf
        · simp only [c1, c2, if_false, Functor.map] at hf
          cases hf
          refine ⟨rfl, h1, by simpa using h2, by simp; omega, by show _ + _ ≤ _; omega, ?_⟩
          simp only [utf8ByteSize_intercalate_cons, ← h5]
          by_cases he : s.2.2.2 = [] <;> simp [he] at hc ⊢ <;> omega
    · intro a rest s s' hP hf
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hP
      generalize hc : (if s.2.2.2.isEmpty = true then 0 else 1) = c at hf
      have hsuf : s.2.2.2 <:+ L := ⟨_, h2⟩
      by_cases c1 : s.2.2.2.length ≥ maxLines
      · simp only [c1, if_true, pure] at hf
        cases hf
        exact ⟨fun _ => ⟨hsuf, h3, h4, h5, by simp⟩, by simp⟩
      · by_cases c2 : s.2.2.1 + (a.utf8ByteSize + c) > maxBytes
        · simp only [c1, c2, if_true, if_false, pure] at hf
          split at hf
          · rename_i he
            cases hf
            refine ⟨by simp, ?_⟩
            intro tr htr
            cases htr
            have he' : s.2.2.2 = [] := by simpa using he
            rw [he'] at h2 h5 hc
            simp at hc h5
            refine ⟨a, ?_, by simp [← hc, h5] at c2; omega, rfl⟩
            rw [← h2]; simp
          · cases hf
            exact ⟨fun _ => ⟨hsuf, h3, h4, h5, by simp⟩, by simp⟩
        · simp only [c1, c2, if_false, Functor.map] at hf
          cases hf
    · intro s hP
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hP
      simp at h2
      exact ⟨fun _ => ⟨by simp [h2], h3, h4, h5, fun _ => h2⟩, by simp [h0]⟩
    · simp [tailInv, L]
  clear hR
  obtain ⟨hn, hs⟩ := hQ
  rcases R with ⟨o, by_, bytes, kept⟩
  cases o with
  | none =>
    obtain ⟨p1, p2, p3, p4, p5⟩ := hn rfl
    have hdrop : kept = L.drop (L.length - kept.length) := by
      obtain ⟨u, hu⟩ := p1
      rw [← hu]; simp
    refine ⟨p4, fun _ => ⟨p2, p3, ?_, fun h => ?_⟩, fun h => by cases h⟩
    · show "\n".intercalate kept = "\n".intercalate (L.drop (L.length - kept.length))
      rw [← hdrop]
    · have h' : (!by_.isEmpty) = false := h
      have : by_ = "" := by simpa using h'
      show kept.length = L.length
      have := p5 this
      simp only at this
      rw [this]
  | some tr =>
    obtain ⟨line, hl, hsz, rfl⟩ := hs tr rfl
    refine ⟨rfl, fun h => Bool.noConfusion (h : true = false), fun _ => ⟨rfl, rfl, line, hl, hsz, rfl⟩⟩

/-- The text `truncateTail` returns is never larger than `maxBytes`. -/
theorem truncateTail_content_size_le (text : String) (maxLines maxBytes : Nat) :
    (truncateTail text maxLines maxBytes).content.utf8ByteSize ≤ maxBytes := by
  obtain ⟨h1, h2, h3⟩ := truncateTail_spec text maxLines maxBytes
  cases hp : (truncateTail text maxLines maxBytes).lastLinePartial with
  | false =>
    have := (h2 hp).2.1
    omega
  | true =>
    obtain ⟨_, _, line, _, _, hc⟩ := h3 hp
    rw [hc]
    exact tailWithinBytes_size_le line maxBytes

/-- The byte count `truncateTail` reports is never larger than `maxBytes`. -/
theorem truncateTail_outputBytes_le (text : String) (maxLines maxBytes : Nat) :
    (truncateTail text maxLines maxBytes).outputBytes ≤ maxBytes := by
  rw [(truncateTail_spec text maxLines maxBytes).1]
  exact truncateTail_content_size_le text maxLines maxBytes

/-! ## Regression examples: an over-long line cut inside a character -/

namespace Truncation

theorem splitOn_emoji : "😀".splitOn "\n" = ["😀"] := by
  simp only [String.splitOn]
  rw [if_neg (by decide)]
  rw [String.splitOnAux]
  rw [if_neg (by decide +kernel)]
  rw [if_neg (by decide +kernel)]
  rw [String.splitOnAux]
  rw [if_pos (by decide +kernel)]
  decide +kernel

theorem splitOn_a_emoji : "a😀".splitOn "\n" = ["a😀"] := by
  simp only [String.splitOn]
  rw [if_neg (by decide)]
  rw [String.splitOnAux]
  rw [if_neg (by decide +kernel)]
  rw [if_neg (by decide +kernel)]
  rw [String.splitOnAux]
  rw [if_neg (by decide +kernel)]
  rw [if_neg (by decide +kernel)]
  rw [String.splitOnAux]
  rw [if_pos (by decide +kernel)]
  decide +kernel

end Truncation
open Truncation

/-- With a 2-byte limit, the 4-byte emoji does not fit, and nothing of it is kept (the old
byte cut returned two U+FFFD characters, 6 bytes). -/
theorem truncateTail_emoji_two_bytes :
    let t := truncateTail "😀" (maxBytes := 2)
    t.lastLinePartial = true ∧ t.content = "" ∧ t.outputBytes = 0 := by
  intro t
  unfold t truncateTail
  rw [splitOn_emoji]
  decide +kernel

/-- With a 4-byte limit, `a😀` (5 bytes) keeps the whole emoji and drops the `a`. -/
theorem truncateTail_emoji_four_bytes :
    let t := truncateTail "a😀" (maxBytes := 4)
    t.lastLinePartial = true ∧ t.content = "😀" ∧ t.outputBytes = 4 := by
  intro t
  unfold t truncateTail
  rw [splitOn_a_emoji]
  decide +kernel

end LeanAgentProofs
