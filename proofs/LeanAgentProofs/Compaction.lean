-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent
import LeanAgentProofs.Private

/-! # Compaction keeps whole tool exchanges

`LeanAgent.prepareCompaction` (`LeanAgent/Compaction.lean`) picks the entry where verbatim history resumes
after a compaction. The theorem `LeanAgentProofs.prepareCompaction_firstKept` shows that the kept
messages always start with a user or assistant message, never with a tool result, and that the
most recent entry carrying a user or assistant message is kept.

The `for` and `while` loops are reasoned about through generic invariant lemmas
(`forIn_option_inv`, and `loop_option_inv`, which uses `Lean.Loop.forIn_eq_of_monadTail`). -/

namespace LeanAgentProofs.Compaction
open LeanAgent Lean

/-- The private `isCutRole`: entries with a user or assistant message are cut points. -/
theorem isCutRole_eq (m : LeanAgent.Message) :
    (private% LeanAgent.Compaction LeanAgent.isCutRole) m = (m.role == "user" || m.role == "assistant") := rfl

/-- A context edit removes a message or rewrites its content; it never adds messages. -/
theorem applyEdit_size_le (edit : Json) (msgs : Array LeanAgent.Message) :
    ((private% LeanAgent.Session LeanAgent.applyEdit) edit msgs).size ≤ msgs.size := by
  show (match field? edit "replacement" with
    | none | some .null => (#[] : Array LeanAgent.Message)
    | some r =>
      let content := match field? r "content" with
        | some (.str s) => #[Content.text s]
        | some (.arr xs) => xs.filterMap Content.ofJson?
        | _ => #[]
      msgs.map fun (m : LeanAgent.Message) => match m with
        | .user _ ts => LeanAgent.Message.user content ts
        | .assistant a => LeanAgent.Message.assistant { a with content }
        | .toolResult t => LeanAgent.Message.toolResult { t with content }
        | m => m).size ≤ msgs.size
  split <;> simp

/-- Every entry type other than `compaction` contributes at most one model message. -/
theorem contextMessages_size_le (e : Entry) (h : e.type ≠ "compaction") :
    e.contextMessages.size ≤ 1 := by
  unfold Entry.contextMessages
  split
  · cases (e.message?.bind Message.ofJson?) <;> simp
  · simp
  · dsimp only; split <;> simp
  · contradiction
  · simp

theorem projectEntries_size (path : Array Entry) :
    (projectEntries path).size = (contextEntries path).size := by
  simp [projectEntries]

/-- So does every non-compaction entry of the projected context, after context edits. -/
theorem projectEntries_msgs_size_le (path : Array Entry) (k : Nat) (hk : k < (projectEntries path).size)
    (h : (projectEntries path)[k].1.type ≠ "compaction") : (projectEntries path)[k].2.size ≤ 1 := by
  simp only [projectEntries, Array.getElem_map, Array.getElem_zipIdx] at h ⊢
  have key : ∀ (e : Entry) (msgs : Array LeanAgent.Message), e.type ≠ "compaction" →
      (if (e.type == "compaction" && decide (0 + k > 0)) = true then #[] else e.contextMessages) = msgs →
      msgs.size ≤ 1 := by
    intro e msgs he hm
    subst hm
    have : (e.type == "compaction") = false := by simpa using he
    simp only [this, Bool.false_and]
    exact contextMessages_size_le e he
  split at h <;> split <;> simp_all
  exact Nat.le_trans (applyEdit_size_le _ _) (key _ h)

/-- A `for` loop over a list in `Option` preserves any invariant its body preserves. -/
theorem forIn_option_inv {α β : Type} (P : β → Prop) (f : α → β → Option (ForInStep β))
    (hf : ∀ a b s, P b → f a b = some s → P s.value) :
    ∀ (l : List α) (b r : β), P b → forIn l b f = some r → P r := by
  intro l
  induction l with
  | nil => intro b r hb h; simp at h; exact h ▸ hb
  | cons a as ih =>
    intro b r hb h
    simp only [List.forIn_cons] at h
    cases hfa : f a b with
    | none => simp [hfa] at h
    | some s =>
      have hs := hf a b s hb hfa
      rw [hfa] at h
      cases s with
      | done b' => simp at h; exact h ▸ hs
      | yield b' => exact ih b' r hs h

/-- A `while` loop in `Option` preserves any invariant its body preserves, when each iteration
decreases a measure. -/
theorem loop_option_inv {β : Type} (P : β → Prop) (μ : β → Nat) (f : Unit → β → Option (ForInStep β))
    (hf : ∀ b s, P b → f () b = some s → P s.value ∧ ∀ b', s = .yield b' → μ b' < μ b) :
    ∀ (b r : β), P b → forIn Lean.Loop.mk b f = some r → P r := by
  intro b
  induction h : μ b using Nat.strongRecOn generalizing b with
  | _ n ih =>
    intro r hb hr
    have hr' : Lean.Loop.forIn Lean.Loop.mk b f = some r := hr
    rw [Lean.Loop.forIn_eq_of_monadTail] at hr'
    cases hfb : f () b with
    | none => simp [hfb] at hr'
    | some s =>
      obtain ⟨hs, hdec⟩ := hf b s hb hfb
      rw [hfb] at hr'
      cases s with
      | done b' => simp at hr'; exact hr' ▸ hs
      | yield b' =>
        exact ih (μ b') (h ▸ hdec b' rfl) b' rfl r hs hr'

theorem ite_some {α : Type} {c : Prop} [Decidable c] {x y : Option α} {p : α → Prop}
    (hx : ∀ a, x = some a → p a) (hy : ∀ a, y = some a → p a) :
    ∀ a, (if c then x else y) = some a → p a := by
  intro a h; split at h
  · exact hx a h
  · exact hy a h

/-- Skipping list elements that contribute nothing to a `flatMap`. -/
theorem drop_flatMap_skip {β γ : Type} (L : List β) (g : β → List γ) (a c : Nat) (hac : a ≤ c)
    (hc : c ≤ L.length) (hempty : ∀ k (hk : k < L.length), a ≤ k → k < c → g L[k] = []) :
    (L.drop a).flatMap g = (L.drop c).flatMap g := by
  induction h : c - a generalizing a with
  | zero =>
    have : a = c := by omega
    subst this; rfl
  | succ n ih =>
    have ha : a < L.length := by omega
    rw [List.drop_eq_getElem_cons ha, List.flatMap_cons, hempty a ha (Nat.le_refl _) (by omega),
      List.nil_append]
    exact ih (a + 1) (by omega) (fun k hk h1 h2 => hempty k hk (by omega) h2) (by omega)

theorem extract_flatMap_toList (P : Array (Entry × Array LeanAgent.Message)) (a : Nat) :
    ((P.extract a P.size).flatMap (·.2)).toList = (P.toList.drop a).flatMap (fun x => x.2.toList) := by
  rw [Array.toList_flatMap, Array.toList_extract, List.extract_eq_take_drop,
    List.take_of_length_le (by simp)]

end LeanAgentProofs.Compaction

namespace LeanAgentProofs
open LeanAgent Lean Compaction

/-- **Compaction cut point.** When `prepareCompaction` returns a plan, its `firstKeptEntryId`
names a projected entry `i` such that the messages kept verbatim (those of entries `i`, `i+1`,
...) are nonempty and start with a user or assistant message, never with a tool result or a
system message. So a tool call and its results are never split with the results kept and the
call summarized away. Moreover the most recent entry that carries a user or assistant message is
kept (`i ≤ j`). -/
theorem prepareCompaction_firstKept (path : Array Entry) (s : CompactionSettings) (plan : CompactionPlan)
    (h : prepareCompaction path s = some plan) :
    ∃ i, ∃ hi : i < (projectEntries path).size,
      (projectEntries path)[i].1.id = plan.firstKeptEntryId ∧
      (∃ m rest, (((projectEntries path).extract i (projectEntries path).size).flatMap (·.2)).toList =
          m :: rest ∧ (m.role = "user" ∨ m.role = "assistant")) ∧
      (∀ j (hj : j < (projectEntries path).size),
        (∃ m ∈ (projectEntries path)[j].2, m.role = "user" ∨ m.role = "assistant") →
        (∀ k (hk : k < (projectEntries path).size), j < k →
          ∀ m ∈ (projectEntries path)[k].2, m.role ≠ "user" ∧ m.role ≠ "assistant") →
        i ≤ j) := by
  unfold prepareCompaction at h
  cases hb : path.back? with
  | none => rw [hb] at h; cases h
  | some last =>
    rw [hb] at h
    lift_lets at h
    extract_lets P prevIdx previous start stop allMsgs tokensBefore cutPoints acc0 gather jp at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h
    simp only [Option.pure_def, Option.bind_some, jp] at h
    simp only [Option.bind_eq_bind] at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨first, hfirst, h⟩ := h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨acc1, cut1⟩, hr1, h⟩ := h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨cut2, hcut2, h⟩ := h
    -- The plan keeps entry `cut2`, the `while` loop's result.
    have hid : plan.firstKeptEntryId = P[cut2]!.fst.id := by
      refine ite_some (p := fun plan => plan.firstKeptEntryId = P[cut2]!.fst.id) ?_ ?_ plan h
      · intro a ha; cases ha
      · intro a ha; cases ha; rfl
    clear h
    -- After the `for` loop the cut is one of the cut points.
    have hmem1 : cut1 ∈ cutPoints := by
      refine forIn_option_inv (fun r : MProd Nat Nat => r.snd ∈ cutPoints) _ ?_ _ _ _ ?_ hr1
      · intro i b st hb hst
        simp only [Option.bind_some] at hst
        split at hst
        · cases hst; exact hb
        split at hst
        · cases hst; exact hb
        split at hst
        · cases hst
          simp only [ForInStep.value]
          cases hf : List.find? (fun x => decide (x ≥ i)) cutPoints with
          | some x => exact List.mem_of_find?_eq_some hf
          | none =>
            cases hl : cutPoints.getLast? with
            | some x => exact List.mem_of_getLast? hl
            | none => exact List.mem_of_head? hfirst
        · cases hst; exact hb
      · exact List.mem_of_head? hfirst
    -- The `while` loop only moves the cut back over non-compaction entries without messages.
    have hloop : cut2 ≤ cut1 ∧ ∀ k, cut2 ≤ k → k < cut1 →
        P[k]!.fst.type ≠ "compaction" ∧ P[k]!.snd.isEmpty = true := by
      refine loop_option_inv (fun r => r ≤ cut1 ∧ ∀ k, r ≤ k → k < cut1 →
        P[k]!.fst.type ≠ "compaction" ∧ P[k]!.snd.isEmpty = true) id _ ?_ cut1 cut2
        ⟨Nat.le_refl _, fun k h1 h2 => absurd h2 (by omega)⟩ hcut2
      intro b st hb hst
      split at hst
      · rename_i hc
        simp only [Option.bind_some] at hst
        cases hst
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
        simp only [ForInStep.value]
        refine ⟨⟨by omega, fun k h1 h2 => ?_⟩, fun b' hb' => ?_⟩
        · by_cases hk : k = b - 1
          · subst hk; exact ⟨hc.1.2, hc.2⟩
          · exact hb.2 k (by omega) h2
        · cases hb'; simp only [id]; omega
      · cases hst
        exact ⟨hb, fun b' hb' => by cases hb'⟩
    -- What it means to be a cut point.
    have hP : P = projectEntries path := rfl
    simp only [cutPoints, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hmem1
    obtain ⟨hlt, ⟨-, hnc⟩, hany⟩ := hmem1
    have hlt : cut1 < P.size := hlt
    rw [getElem!_pos P cut1 hlt] at hnc hany
    obtain ⟨j0, hj0, hrole⟩ := Array.any_eq_true.mp hany
    rw [isCutRole_eq] at hrole
    have hsz : P[cut1].2.size ≤ 1 := projectEntries_msgs_size_le path cut1 hlt hnc
    have hj0' : j0 = 0 := by omega
    subst hj0'
    have hone : P[cut1].2.toList = [P[cut1].2[0]] := by
      apply List.ext_getElem
      · simp; omega
      · intro n h1 h2
        simp at h2; subst h2; simp
    obtain ⟨hle, hskip⟩ := hloop
    have hcut2lt : cut2 < P.size := by omega
    show ∃ i, ∃ hi : i < P.size, P[i].1.id = plan.firstKeptEntryId ∧
      (∃ m rest, ((P.extract i P.size).flatMap (·.2)).toList = m :: rest ∧
        (m.role = "user" ∨ m.role = "assistant")) ∧
      (∀ j (hj : j < P.size), (∃ m ∈ P[j].2, m.role = "user" ∨ m.role = "assistant") →
        (∀ k (hk : k < P.size), j < k → ∀ m ∈ P[k].2, m.role ≠ "user" ∧ m.role ≠ "assistant") → i ≤ j)
    refine ⟨cut2, hcut2lt, ?_, ⟨P[cut1].2[0], (P.toList.drop (cut1 + 1)).flatMap (fun x => x.2.toList), ?_, ?_⟩, ?_⟩
    · rw [hid, getElem!_pos P cut2 hcut2lt]
    · rw [extract_flatMap_toList,
        drop_flatMap_skip P.toList (fun x => x.2.toList) cut2 cut1 hle (by simp; omega) ?_,
        List.drop_eq_getElem_cons (by simp; omega), List.flatMap_cons]
      · simp only [Array.getElem_toList, hone, List.cons_append, List.nil_append]
      · intro k hk h1 h2
        have := (hskip k h1 h2).2
        rw [getElem!_pos P k (by simpa using hk)] at this
        simp only [Array.getElem_toList, Array.isEmpty_iff] at this ⊢
        simp [this]
    · simpa using hrole
    · intro j hj ⟨m, hm, hmr⟩ hlast
      apply Classical.byContradiction
      intro hji
      have := hlast cut1 hlt (by omega) (P[cut1].2[0]) (by simp)
      simp only [Bool.or_eq_true, beq_iff_eq] at hrole
      exact (hrole.elim this.1 this.2)

end LeanAgentProofs
