-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent

/-! Tool-call and tool-result pairing in `LeanAgent.transformMessages` (`LeanAgent/Transcript.lean`).

Every provider replays the transcript through `transformMessages`, which drops errored and
aborted assistant turns, drops tool results that do not answer an open call of the turn they
follow, and adds an error result for each call left without one. The main theorems are
`transformMessages_toolCall_answered`, `transformMessages_result_has_call`,
`transformMessages_exactly_one_result`, and `transformMessages_no_failed_turns`; the helpers live
in `LeanAgentProofs.Transcript`. -/
namespace LeanAgentProofs.Transcript
open LeanAgent

/-! ## Definitions used in the statements -/

/-- The ids of an assistant message's tool calls, in order. -/
def callIds (a : AssistantMessage) : List String := a.toolCallInfos.toList.map (·.id)

/-- The ids of the tool results at the head of a list, up to the first message that is not a
tool result. -/
def leadingResultIds : List LeanAgent.Message → List String
  | .toolResult r :: rest => r.toolCallId :: leadingResultIds rest
  | _ => []

/-- Every assistant message is directly followed by a run of tool results that contains a
result for each of its tool calls. -/
def Paired : List LeanAgent.Message → Prop
  | [] => True
  | .assistant a :: rest => (∀ id ∈ callIds a, id ∈ leadingResultIds rest) ∧ Paired rest
  | .system _ :: rest => Paired rest
  | .user .. :: rest => Paired rest
  | .toolResult _ :: rest => Paired rest

/-! ## List lemmas -/

theorem mem_leadingResultIds_append {xs ys : List LeanAgent.Message} {id : String}
    (h : id ∈ leadingResultIds xs) : id ∈ leadingResultIds (xs ++ ys) := by
  induction xs with
  | nil => simp [leadingResultIds] at h
  | cons m xs ih =>
    cases m <;> simp_all [leadingResultIds]
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (ih h)

theorem leadingResultIds_map_append {α : Type} (l : List α) (f : α → ToolResultMessage)
    (ys : List LeanAgent.Message) :
    leadingResultIds ((l.map fun c => LeanAgent.Message.toolResult (f c)) ++ ys) =
      l.map (fun c => (f c).toolCallId) ++ leadingResultIds ys := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [leadingResultIds, ih]

theorem leadingResultIds_map {α : Type} (l : List α) (f : α → ToolResultMessage) :
    leadingResultIds (l.map fun c => LeanAgent.Message.toolResult (f c)) = l.map (fun c => (f c).toolCallId) := by
  simpa [leadingResultIds] using leadingResultIds_map_append l f []

theorem leadingResultIds_results_append (R : List ToolResultMessage) (ys : List LeanAgent.Message) :
    leadingResultIds (R.map LeanAgent.Message.toolResult ++ ys) = R.map (·.toolCallId) ++ leadingResultIds ys := by
  induction R with
  | nil => rfl
  | cons c l ih => simp [leadingResultIds, ih]

theorem Paired.append {xs ys : List LeanAgent.Message} (hx : Paired xs) (hy : Paired ys) :
    Paired (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons m xs ih =>
    cases m with
    | assistant a =>
      simp only [Paired, List.cons_append] at hx ⊢
      exact ⟨fun id h => mem_leadingResultIds_append (hx.1 id h), ih hx.2⟩
    | system => simp only [Paired, List.cons_append] at hx ⊢; exact ih hx
    | user => simp only [Paired, List.cons_append] at hx ⊢; exact ih hx
    | toolResult => simp only [Paired, List.cons_append] at hx ⊢; exact ih hx

theorem Paired.of_noAssistant {l : List LeanAgent.Message} (h : ∀ a, LeanAgent.Message.assistant a ∉ l) :
    Paired l := by
  induction l with
  | nil => trivial
  | cons m l ih =>
    have h' : ∀ a, LeanAgent.Message.assistant a ∉ l := fun a ha => h a (List.mem_cons_of_mem _ ha)
    cases m with
    | assistant a => exact absurd (List.mem_cons_self) (h a)
    | system => exact ih h'
    | user => exact ih h'
    | toolResult => exact ih h'

/-! ## Loops in `Id` -/

theorem forIn_bind_inv {α β γ : Type} (xs : Array α) (b : β) (f : α → β → Id (ForInStep β))
    (k : β → Id γ) (P : β → Prop) (Q : γ → Prop) (h0 : P b)
    (hf : ∀ a b, P b → P (f a b).run.value) (hk : ∀ b, P b → Q (k b).run) :
    Q (forIn xs b f >>= k).run := by
  rw [← Array.forIn_toList]
  suffices h : ∀ (l : List α) b, P b → P (forIn l b f).run from hk _ (h _ _ h0)
  intro l
  induction l with
  | nil => intro b hb; simpa using hb
  | cons a l ih =>
    intro b hb
    rw [List.forIn_cons]
    have := hf a b hb
    generalize f a b = s at this ⊢
    match s, this with
    | .done b', h => exact h
    | .yield b', h => exact ih b' h

/-! ## Results attached to their calls, and runs without repeats -/

/-- Each tool result sits in the run of tool results right after an assistant message (`cur` is
that message while inside its run) and answers one of its calls. -/
def Attached : Option AssistantMessage → List LeanAgent.Message → Prop
  | _, [] => True
  | _, .assistant a :: rest => Attached (some a) rest
  | some a, .toolResult r :: rest => r.toolCallId ∈ callIds a ∧ Attached (some a) rest
  | none, .toolResult _ :: _ => False
  | _, .system _ :: rest => Attached none rest
  | _, .user _ _ :: rest => Attached none rest

/-- The run of tool results after each assistant message repeats no id. -/
def NodupRuns : List LeanAgent.Message → Prop
  | [] => True
  | .assistant _ :: rest => (leadingResultIds rest).Nodup ∧ NodupRuns rest
  | .toolResult _ :: rest => NodupRuns rest
  | .system _ :: rest => NodupRuns rest
  | .user _ _ :: rest => NodupRuns rest

/-- The list does not start with a tool result. -/
def NoResultHead (l : List LeanAgent.Message) : Prop := ∀ r, l.head? ≠ some (.toolResult r)

/-- The output properties the second pass maintains on its closed prefix. -/
def Good (l : List LeanAgent.Message) : Prop := Paired l ∧ Attached none l ∧ NodupRuns l

theorem Attached.mono {st : Option AssistantMessage} {ys : List LeanAgent.Message}
    (h : Attached none ys) : Attached st ys := by
  cases ys with
  | nil => trivial
  | cons m ys =>
    cases m with
    | assistant a => exact h
    | toolResult r => exact absurd h id
    | system s => cases st <;> exact h
    | user c t => cases st <;> exact h

theorem Attached.append {st : Option AssistantMessage} {xs ys : List LeanAgent.Message}
    (hx : Attached st xs) (hy : Attached none ys) : Attached st (xs ++ ys) := by
  induction xs generalizing st with
  | nil => exact hy.mono
  | cons m xs ih =>
    cases m with
    | assistant a => exact ih hx
    | toolResult r =>
      cases st with
      | none => exact absurd hx id
      | some a => exact ⟨hx.1, ih hx.2⟩
    | system s => cases st <;> exact ih hx
    | user c t => cases st <;> exact ih hx

theorem Attached.of_systems {st : Option AssistantMessage} {l : List LeanAgent.Message}
    (h : ∀ m ∈ l, ∃ s, m = .system s) : Attached st l := by
  induction l generalizing st with
  | nil => trivial
  | cons m l ih =>
    obtain ⟨s, rfl⟩ := h m List.mem_cons_self
    cases st <;> exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm))

theorem Attached.results {a : AssistantMessage} (R : List ToolResultMessage) {ys : List LeanAgent.Message}
    (hR : ∀ r ∈ R, r.toolCallId ∈ callIds a) (hy : Attached (some a) ys) :
    Attached (some a) (R.map LeanAgent.Message.toolResult ++ ys) := by
  induction R with
  | nil => exact hy
  | cons r R ih =>
    exact ⟨hR r List.mem_cons_self, ih (fun r' h => hR r' (List.mem_cons_of_mem _ h))⟩

theorem leadingResultIds_append_of_noResultHead (xs : List LeanAgent.Message) {ys : List LeanAgent.Message}
    (hy : NoResultHead ys) : leadingResultIds (xs ++ ys) = leadingResultIds xs := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons m ys =>
      cases m with
      | toolResult r => exact absurd rfl (hy r)
      | assistant => rfl
      | system => rfl
      | user => rfl
  | cons m xs ih =>
    cases m with
    | toolResult r => simp [leadingResultIds, ih]
    | assistant => rfl
    | system => rfl
    | user => rfl

theorem NodupRuns.append {xs ys : List LeanAgent.Message} (hx : NodupRuns xs) (hy : NodupRuns ys)
    (hh : NoResultHead ys) : NodupRuns (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons m xs ih =>
    cases m with
    | assistant a =>
      simp only [NodupRuns, List.cons_append] at hx ⊢
      rw [leadingResultIds_append_of_noResultHead xs hh]
      exact ⟨hx.1, ih hx.2⟩
    | toolResult r => exact ih hx
    | system s => exact ih hx
    | user c t => exact ih hx

theorem NodupRuns.of_noAssistant {l : List LeanAgent.Message} (h : ∀ a, LeanAgent.Message.assistant a ∉ l) :
    NodupRuns l := by
  induction l with
  | nil => trivial
  | cons m l ih =>
    have h' : ∀ a, LeanAgent.Message.assistant a ∉ l := fun a ha => h a (List.mem_cons_of_mem _ ha)
    cases m with
    | assistant a => exact absurd List.mem_cons_self (h a)
    | toolResult => exact ih h'
    | system => exact ih h'
    | user => exact ih h'

theorem leadingResultIds_of_systems {l : List LeanAgent.Message} (h : ∀ m ∈ l, ∃ s, m = .system s) :
    leadingResultIds l = [] := by
  cases l with
  | nil => rfl
  | cons m l =>
    obtain ⟨s, rfl⟩ := h m List.mem_cons_self
    rfl

theorem noResultHead_of_systems {l : List LeanAgent.Message} (h : ∀ m ∈ l, ∃ s, m = .system s) :
    NoResultHead l := by
  intro r hr
  cases l with
  | nil => simp at hr
  | cons m l =>
    obtain ⟨s, rfl⟩ := h m List.mem_cons_self
    simp at hr

theorem noAssistant_of_systems {l : List LeanAgent.Message} (h : ∀ m ∈ l, ∃ s, m = .system s) :
    ∀ a, LeanAgent.Message.assistant a ∉ l := by
  intro a ha
  obtain ⟨s, hs⟩ := h _ ha
  cases hs

theorem Good.append_single {l : List LeanAgent.Message} (hl : Good l) (m : LeanAgent.Message)
    (hm : (∃ s, m = .system s) ∨ (∃ c t, m = .user c t)) : Good (l ++ [m]) := by
  obtain ⟨hp, ha, hn⟩ := hl
  rcases hm with ⟨s, rfl⟩ | ⟨c, t, rfl⟩
  · exact ⟨hp.append trivial, ha.append trivial, hn.append trivial (by intro r; simp)⟩
  · exact ⟨hp.append trivial, ha.append trivial, hn.append trivial (by intro r; simp)⟩

theorem Good.append_systems {l held : List LeanAgent.Message} (hl : Good l)
    (h : ∀ m ∈ held, ∃ s, m = .system s) : Good (l ++ held) :=
  ⟨hl.1.append (Paired.of_noAssistant (noAssistant_of_systems h)), hl.2.1.append (Attached.of_systems h),
    hl.2.2.append (NodupRuns.of_noAssistant (noAssistant_of_systems h)) (noResultHead_of_systems h)⟩

/-! ## The calls `flush` closes -/

/-- The calls `flush` closes: each unresolved call id once, in order. -/
def missingCalls (pending : Array ToolCallInfo) (resolved : Array String) : Array ToolCallInfo :=
  pending.foldl (fun acc c =>
    if (resolved.contains c.id || acc.any fun x => x.id == c.id) = true then acc else acc.push c) #[]

theorem missing_foldl (resolved : Array String) (S : List ToolCallInfo) (l : List ToolCallInfo)
    (acc : Array ToolCallInfo) (hl : ∀ c ∈ l, c ∈ S)
    (h1 : ∀ c ∈ acc.toList, c ∈ S ∧ c.id ∉ resolved.toList) (h2 : (acc.toList.map (·.id)).Nodup) :
    let res := l.foldl (fun acc c =>
      if (resolved.contains c.id || acc.any fun x => x.id == c.id) = true then acc else acc.push c) acc
    (∀ c ∈ res.toList, c ∈ S ∧ c.id ∉ resolved.toList) ∧ (res.toList.map (·.id)).Nodup ∧
      (∀ c ∈ l, c.id ∉ resolved.toList → c.id ∈ res.toList.map (·.id)) ∧
      (∀ x ∈ acc.toList.map (·.id), x ∈ res.toList.map (·.id)) := by
  induction l generalizing acc with
  | nil => exact ⟨h1, h2, by simp, fun x hx => hx⟩
  | cons c l ih =>
    simp only [List.foldl_cons]
    have hl' : ∀ c ∈ l, c ∈ S := fun c' h => hl c' (List.mem_cons_of_mem _ h)
    split
    · rename_i hcond
      obtain ⟨r1, r2, r3, r4⟩ := ih acc hl' h1 h2
      refine ⟨r1, r2, ?_, r4⟩
      intro c' hc' hnr
      rcases List.mem_cons.mp hc' with rfl | hc'
      · simp only [Bool.or_eq_true, Array.contains_iff_mem, Array.any_eq_true, beq_iff_eq] at hcond
        rcases hcond with hr | ⟨i, hi, hid⟩
        · exact absurd (by simpa using hr) hnr
        · apply r4
          simp only [List.mem_map]
          exact ⟨acc[i], by simp, hid⟩
      · exact r3 c' hc' hnr
    · rename_i hcond
      simp only [Bool.or_eq_true, Array.contains_iff_mem, Array.any_eq_true, beq_iff_eq, not_or,
        not_exists] at hcond
      have h1' : ∀ c' ∈ (acc.push c).toList, c' ∈ S ∧ c'.id ∉ resolved.toList := by
        intro c' hc'
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc'
        rcases hc' with hc' | rfl
        · exact h1 c' hc'
        · exact ⟨hl c' List.mem_cons_self, by simpa using hcond.1⟩
      have h2' : ((acc.push c).toList.map (·.id)).Nodup := by
        simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨h2, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        simp only [List.mem_map] at hx
        obtain ⟨d, hd, rfl⟩ := hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
        intro heq
        exact hcond.2 i (by simpa using hi) (by simpa using heq)
      obtain ⟨r1, r2, r3, r4⟩ := ih (acc.push c) hl' h1' h2'
      refine ⟨r1, r2, ?_, fun x hx => r4 x (by simp [hx])⟩
      intro c' hc' hnr
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact r4 _ (by simp)
      · exact r3 c' hc' hnr

theorem missingCalls_spec (pending : Array ToolCallInfo) (resolved : Array String) :
    (∀ c ∈ (missingCalls pending resolved).toList, c ∈ pending.toList ∧ c.id ∉ resolved.toList) ∧
      ((missingCalls pending resolved).toList.map (·.id)).Nodup ∧
      (∀ c ∈ pending.toList, c.id ∉ resolved.toList →
        c.id ∈ (missingCalls pending resolved).toList.map (·.id)) := by
  unfold missingCalls
  rw [← Array.foldl_toList]
  obtain ⟨r1, r2, r3, -⟩ := missing_foldl resolved pending.toList pending.toList #[] (fun _ h => h)
    (by simp) (by simp)
  exact ⟨r1, r2, r3⟩

/-! ## The second pass of `transformMessages` -/

/-- An assistant message that the provider can replay: not errored or aborted. -/
def Replayable (a : AssistantMessage) : Prop := a.stopReason ≠ .error ∧ a.stopReason ≠ .aborted

/-- Loop invariant of the second pass. Either the last assistant's calls are all resolved and
`out` is already good, or `out` ends with that assistant followed only by results for distinct
ones of its calls, whose ids are `resolved`. Held messages are system messages. -/
def PassInv (held out : Array LeanAgent.Message) (pending : Array ToolCallInfo) (resolved : Array String) : Prop :=
  (∀ m ∈ held.toList, ∃ s, m = .system s) ∧
  (∀ a, LeanAgent.Message.assistant a ∈ out.toList → Replayable a) ∧
  ((Good out.toList ∧ ∀ c ∈ pending.toList, c.id ∈ resolved.toList) ∨
   (∃ (base : List LeanAgent.Message) (a : AssistantMessage) (R : List ToolResultMessage),
      out.toList = base ++ LeanAgent.Message.assistant a :: R.map LeanAgent.Message.toolResult ∧
      Good base ∧ pending = a.toolCallInfos ∧ resolved.toList = R.map (·.toolCallId) ∧
      (R.map (·.toolCallId)).Nodup ∧ ∀ r ∈ R, r.toolCallId ∈ callIds a))

theorem noAssistant_map_toolResult {α : Type} (l : List α) (f : α → ToolResultMessage) :
    ∀ a, LeanAgent.Message.assistant a ∉ l.map fun c => LeanAgent.Message.toolResult (f c) := by
  intro a h
  simp at h

theorem noAssistant_append {xs ys : List LeanAgent.Message} (hx : ∀ a, LeanAgent.Message.assistant a ∉ xs)
    (hy : ∀ a, LeanAgent.Message.assistant a ∉ ys) : ∀ a, LeanAgent.Message.assistant a ∉ xs ++ ys := by
  intro a h
  rcases List.mem_append.mp h with h | h
  · exact hx a h
  · exact hy a h

theorem mem_callIds_of_mem {a : AssistantMessage} {c : ToolCallInfo} (h : c ∈ a.toolCallInfos.toList) :
    c.id ∈ callIds a := by
  simp only [callIds, List.mem_map]
  exact ⟨c, h, rfl⟩

/-- The synthetic result `flush` adds for a call. -/
def synth (now : Nat) (c : ToolCallInfo) : ToolResultMessage :=
  { toolCallId := c.id, toolName := c.name, content := #[Content.text "No result provided"],
    isError := true, timestamp := now }

/-- What `flush` produces from a state satisfying the invariant. -/
theorem flush_good (now : Nat) {held out : Array LeanAgent.Message} {pending : Array ToolCallInfo}
    {resolved : Array String} (h : PassInv held out pending resolved) :
    let synthetic := (missingCalls pending resolved).map fun c => LeanAgent.Message.toolResult (synth now c)
    Good (out ++ synthetic ++ held).toList ∧
      ∀ a, LeanAgent.Message.assistant a ∈ (out ++ synthetic ++ held).toList → Replayable a := by
  intro synthetic
  obtain ⟨hheld, hok, hcase⟩ := h
  obtain ⟨hm1, hm2, hm3⟩ := missingCalls_spec pending resolved
  have hsyn : synthetic.toList = (missingCalls pending resolved).toList.map
      fun c => LeanAgent.Message.toolResult (synth now c) := by
    simp [synthetic]
  have hrest : ∀ a, LeanAgent.Message.assistant a ∉ synthetic.toList ++ held.toList :=
    noAssistant_append (hsyn ▸ noAssistant_map_toolResult _ _) (noAssistant_of_systems hheld)
  refine ⟨?_, ?_⟩
  · simp only [Array.toList_append, List.append_assoc]
    rcases hcase with ⟨hg, hall⟩ | ⟨base, a, R, hout, hbase, hpend, hres, hnd, hRids⟩
    · have hempty : (missingCalls pending resolved).toList = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro c hc
        exact (hm1 c hc).2 (hall c (hm1 c hc).1)
      rw [hsyn, hempty]
      exact hg.append_systems hheld
    · rw [hout, List.append_assoc, List.cons_append, hsyn]
      have hS : ∀ c ∈ (missingCalls pending resolved).toList, c.id ∈ callIds a :=
        fun c hc => mem_callIds_of_mem (hpend ▸ (hm1 c hc).1)
      have hlead : leadingResultIds (R.map LeanAgent.Message.toolResult ++
          (((missingCalls pending resolved).toList.map fun c => LeanAgent.Message.toolResult (synth now c)) ++
            held.toList)) =
          R.map (·.toolCallId) ++ (missingCalls pending resolved).toList.map (·.id) := by
        rw [leadingResultIds_results_append, leadingResultIds_map_append,
          leadingResultIds_of_systems hheld]
        simp [synth]
      have hnoA : ∀ a', LeanAgent.Message.assistant a' ∉ R.map LeanAgent.Message.toolResult ++
          (((missingCalls pending resolved).toList.map fun c => LeanAgent.Message.toolResult (synth now c)) ++
            held.toList) := by
        exact noAssistant_append (noAssistant_map_toolResult _ _) (hsyn ▸ hrest)
      refine ⟨hbase.1.append ⟨?_, Paired.of_noAssistant hnoA⟩,
        hbase.2.1.append ?_, hbase.2.2.append ⟨?_, NodupRuns.of_noAssistant hnoA⟩ (by intro r; simp)⟩
      · intro id hid
        rw [hlead]
        simp only [callIds, List.mem_map] at hid
        obtain ⟨c, hc, rfl⟩ := hid
        by_cases hr : c.id ∈ resolved.toList
        · apply List.mem_append_left
          rwa [hres] at hr
        · exact List.mem_append_right _ (hm3 c (hpend ▸ hc) hr)
      · show Attached (some a) _
        refine Attached.results R hRids ?_
        have := Attached.results (a := a) ((missingCalls pending resolved).toList.map (synth now))
          (by
            intro r hr
            simp only [List.mem_map] at hr
            obtain ⟨c, hc, rfl⟩ := hr
            exact hS c hc)
          (Attached.of_systems (st := some a) hheld)
        simpa [Function.comp_def] using this
      · rw [hlead, List.nodup_append]
        refine ⟨hnd, hm2, ?_⟩
        intro x hx y hy hxy
        subst hxy
        simp only [List.mem_map] at hy
        obtain ⟨c, hc, rfl⟩ := hy
        exact (hm1 c hc).2 (by rw [hres]; exact hx)
  · intro a ha
    simp only [Array.toList_append, List.append_assoc] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hok a ha
    · exact absurd ha (hrest a)

theorem replayable_of {a : AssistantMessage}
    (h : ¬ (a.stopReason == .error || a.stopReason == .aborted) = true) : Replayable a := by
  unfold Replayable
  cases hs : a.stopReason <;> rw [hs] at h <;>
    first | exact absurd (by decide) h | exact ⟨by simp, by simp⟩

theorem PassInv.closed {out : Array LeanAgent.Message}
    (h : Good out.toList ∧ ∀ a, LeanAgent.Message.assistant a ∈ out.toList → Replayable a) :
    PassInv #[] out #[] #[] :=
  ⟨by simp, h.2, Or.inl ⟨h.1, by simp⟩⟩

theorem PassInv.assistant {out : Array LeanAgent.Message}
    (h : Good out.toList ∧ ∀ a, LeanAgent.Message.assistant a ∈ out.toList → Replayable a)
    (a : AssistantMessage) (ha : Replayable a) :
    PassInv #[] (out.push (.assistant a)) a.toolCallInfos #[] := by
  refine ⟨by simp, ?_, Or.inr ⟨out.toList, a, [], by simp, h.1, rfl, by simp, by simp, by simp⟩⟩
  intro a' ha'
  simp only [Array.toList_push, List.mem_append, List.mem_singleton, LeanAgent.Message.assistant.injEq] at ha'
  rcases ha' with ha' | rfl
  · exact h.2 a' ha'
  · exact ha

theorem PassInv.user {out : Array LeanAgent.Message}
    (h : Good out.toList ∧ ∀ a, LeanAgent.Message.assistant a ∈ out.toList → Replayable a)
    (c : Array Content) (ts : Nat) :
    PassInv #[] (out.push (.user c ts)) #[] #[] := by
  refine ⟨by simp, ?_, Or.inl ⟨?_, by simp⟩⟩
  · intro a' ha'
    simp only [Array.toList_push, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at ha'
    exact h.2 a' ha'
  · simp only [Array.toList_push]
    exact h.1.append_single _ (Or.inr ⟨c, ts, rfl⟩)

theorem PassInv.toolResult {held out : Array LeanAgent.Message} {pending : Array ToolCallInfo}
    {resolved : Array String} (h : PassInv held out pending resolved) (r : ToolResultMessage)
    (hcond : ((pending.any fun x => x.id == r.toolCallId) && !resolved.contains r.toolCallId) = true) :
    PassInv held (out.push (.toolResult r)) pending (resolved.push r.toolCallId) := by
  obtain ⟨hheld, hok, hcase⟩ := h
  simp only [Bool.and_eq_true, Array.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
  obtain ⟨⟨i, hi, hid⟩, hnr0⟩ := hcond
  have hnr : r.toolCallId ∉ resolved.toList := by
    intro h
    rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h)] at hnr0
    cases hnr0
  refine ⟨hheld, ?_, ?_⟩
  · intro a' ha'
    simp only [Array.toList_push, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at ha'
    exact hok a' ha'
  · rcases hcase with ⟨_, hall⟩ | ⟨base, a, R, hout, hbase, hpend, hres, hnd, hRids⟩
    · exact absurd (hid ▸ hall pending[i] (by simp)) hnr
    · refine Or.inr ⟨base, a, R ++ [r], ?_, hbase, hpend, ?_, ?_, ?_⟩
      · simp [hout]
      · simp [hres]
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hnd, by simp, ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy hxy
        exact hnr (by rw [hres]; exact hx)
      · intro r' hr'
        rcases List.mem_append.mp hr' with hr' | hr'
        · exact hRids r' hr'
        · simp only [List.mem_singleton] at hr'
          subst hr'
          rw [← hid]
          exact mem_callIds_of_mem (by rw [← hpend]; simp)

theorem PassInv.hold {held out : Array LeanAgent.Message} {pending : Array ToolCallInfo}
    {resolved : Array String} (h : PassInv held out pending resolved) (s : SystemMessage) :
    PassInv (held.push (.system s)) out pending resolved := by
  obtain ⟨hheld, hok, hcase⟩ := h
  refine ⟨?_, hok, hcase⟩
  intro m hm
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact hheld m hm
  · exact ⟨s, rfl⟩

theorem PassInv.system {held out : Array LeanAgent.Message} {pending : Array ToolCallInfo}
    {resolved : Array String} (h : PassInv held out pending resolved)
    (hall : ¬ (pending.any fun x => !resolved.contains x.id) = true) (s : SystemMessage) :
    PassInv held (out.push (.system s)) pending resolved := by
  obtain ⟨hheld, hok, hcase⟩ := h
  have hall' : ∀ c ∈ pending.toList, c.id ∈ resolved.toList := by
    intro c hc
    have := Array.any_eq_false.mp (Bool.eq_false_iff.mpr hall)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have := this i (by simpa using hi)
    simpa [Array.contains_iff_mem] using this
  refine ⟨hheld, ?_, Or.inl ⟨?_, hall'⟩⟩
  · intro a' ha'
    simp only [Array.toList_push, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at ha'
    exact hok a' ha'
  · simp only [Array.toList_push]
    rcases hcase with ⟨hg, -⟩ | ⟨base, a, R, hout, hbase, hpend, hres, hnd, hRids⟩
    · exact hg.append_single _ (Or.inl ⟨s, rfl⟩)
    · rw [hout, List.append_assoc, List.cons_append]
      have hnoA : ∀ a', LeanAgent.Message.assistant a' ∉ R.map LeanAgent.Message.toolResult ++ [LeanAgent.Message.system s] :=
        noAssistant_append (noAssistant_map_toolResult _ _) (by simp)
      have hlead : leadingResultIds (R.map LeanAgent.Message.toolResult ++ [LeanAgent.Message.system s]) =
          R.map (·.toolCallId) := by
        rw [leadingResultIds_results_append]; simp [leadingResultIds]
      refine ⟨hbase.1.append ⟨?_, Paired.of_noAssistant hnoA⟩, hbase.2.1.append ?_,
        hbase.2.2.append ⟨by rw [hlead]; exact hnd, NodupRuns.of_noAssistant hnoA⟩ (by intro r; simp)⟩
      · intro id hid
        simp only [callIds, List.mem_map] at hid
        obtain ⟨c, hc, rfl⟩ := hid
        rw [hlead, ← hres]
        exact hall' c (hpend ▸ hc)
      · exact Attached.results R hRids trivial

/-- The list form of the pairing properties, plus: no errored or aborted assistant message is
replayed. -/
theorem transformMessages_good_list (messages : Array LeanAgent.Message) (model : Model)
    (normalize : String → String) (now : Nat) :
    Good (transformMessages messages model normalize now).toList ∧
      ∀ a, LeanAgent.Message.assistant a ∈ (transformMessages messages model normalize now).toList →
        Replayable a := by
  unfold transformMessages
  refine forIn_bind_inv _ _ _ _ (fun _ => True)
    (fun (x : Array LeanAgent.Message) => Good x.toList ∧ ∀ a, LeanAgent.Message.assistant a ∈ x.toList → Replayable a)
    trivial (fun _ _ _ => trivial) ?_
  rintro ⟨first, renamed⟩ -
  dsimp only
  refine forIn_bind_inv _ _ _ _ (fun r => PassInv r.1 r.2.1 r.2.2.1 r.2.2.2)
    (fun (x : Array LeanAgent.Message) => Good x.toList ∧ ∀ a, LeanAgent.Message.assistant a ∈ x.toList → Replayable a)
    ?_ ?_ ?_
  · refine ⟨by simp, by simp, Or.inl ⟨⟨trivial, trivial, trivial⟩, by simp⟩⟩
  · rintro m ⟨held, out, pending, resolved⟩ hinv
    dsimp only at hinv
    cases m with
    | assistant a =>
      have hf := flush_good now hinv
      dsimp only
      split
      · exact PassInv.closed hf
      · exact PassInv.assistant hf a (replayable_of (by assumption))
    | toolResult r =>
      dsimp only
      split
      · exact hinv.toolResult r (by assumption)
      · exact hinv
    | user c ts => exact PassInv.user (flush_good now hinv) c ts
    | system s =>
      dsimp only
      split
      · exact hinv.hold s
      · exact hinv.system (by assumption) s
  · rintro ⟨held, out, pending, resolved⟩ hinv
    exact flush_good now hinv

/-! ## Index form -/

theorem exists_of_mem_leadingResultIds {l : List LeanAgent.Message} {id : String}
    (h : id ∈ leadingResultIds l) :
    ∃ (j : Nat) (r : ToolResultMessage), l[j]? = some (LeanAgent.Message.toolResult r) ∧ r.toolCallId = id ∧
      ∀ k : Nat, k < j → ∃ r', l[k]? = some (LeanAgent.Message.toolResult r') := by
  induction l with
  | nil => simp [leadingResultIds] at h
  | cons m l ih =>
    cases m with
    | toolResult r =>
      simp only [leadingResultIds, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, r, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k : ¬ k < 0)⟩
      · obtain ⟨j, r', hj, hid, hk⟩ := ih h
        refine ⟨j + 1, r', by simpa using hj, hid, ?_⟩
        intro k hk'
        cases k with
        | zero => exact ⟨r, rfl⟩
        | succ k => simpa using hk k (by omega)
    | assistant => simp [leadingResultIds] at h
    | system => simp [leadingResultIds] at h
    | user => simp [leadingResultIds] at h

theorem Paired.answered {l : List LeanAgent.Message} (hp : Paired l) {i : Nat} {a : AssistantMessage}
    (hi : l[i]? = some (LeanAgent.Message.assistant a)) {id : String} (hid : id ∈ callIds a) :
    ∃ (j : Nat) (r : ToolResultMessage), i < j ∧ l[j]? = some (LeanAgent.Message.toolResult r) ∧ r.toolCallId = id ∧
      ∀ k : Nat, i < k → k < j → ∃ r', l[k]? = some (LeanAgent.Message.toolResult r') := by
  induction l generalizing i with
  | nil => simp at hi
  | cons m l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      obtain ⟨j, r, hj, hrid, hk⟩ := exists_of_mem_leadingResultIds (hp.1 id hid)
      refine ⟨j + 1, r, by omega, by simpa using hj, hrid, ?_⟩
      intro k hk1 hk2
      cases k with
      | zero => omega
      | succ k => simpa using hk k (by omega)
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have hrest : Paired l := by cases m <;> first | exact hp.2 | exact hp
      obtain ⟨j, r, hij, hj, hrid, hk⟩ := ih hrest hi
      refine ⟨j + 1, r, by omega, by simpa using hj, hrid, ?_⟩
      intro k hk1 hk2
      cases k with
      | zero => omega
      | succ k => simpa using hk k (by omega) (by omega)

theorem Paired.run_mem {l : List LeanAgent.Message} (hp : Paired l) {i : Nat} {a : AssistantMessage}
    (hi : l[i]? = some (LeanAgent.Message.assistant a)) {id : String} (hid : id ∈ callIds a) :
    id ∈ leadingResultIds (l.drop (i + 1)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons m l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simpa using hp.1 id hid
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have hrest : Paired l := by cases m <;> first | exact hp.2 | exact hp
      simpa using ih hrest hi

theorem Attached.tail {st : Option AssistantMessage} {m : LeanAgent.Message} {l : List LeanAgent.Message}
    (h : Attached st (m :: l)) : ∃ st', Attached st' l := by
  cases m with
  | assistant a => exact ⟨_, h⟩
  | toolResult r =>
    cases st with
    | none => exact absurd h id
    | some a => exact ⟨_, h.2⟩
  | system s => cases st <;> exact ⟨_, h⟩
  | user c t => cases st <;> exact ⟨_, h⟩

theorem Attached.leading {a : AssistantMessage} {l : List LeanAgent.Message} (h : Attached (some a) l) :
    ∀ id ∈ leadingResultIds l, id ∈ callIds a := by
  induction l with
  | nil => simp [leadingResultIds]
  | cons m l ih =>
    cases m with
    | toolResult r =>
      intro id hid
      simp only [leadingResultIds, List.mem_cons] at hid
      rcases hid with rfl | hid
      · exact h.1
      · exact ih h.2 id hid
    | assistant => simp [leadingResultIds]
    | system => simp [leadingResultIds]
    | user => simp [leadingResultIds]

theorem Attached.run_ids {st : Option AssistantMessage} {l : List LeanAgent.Message} (h : Attached st l)
    {i : Nat} {a : AssistantMessage} (hi : l[i]? = some (LeanAgent.Message.assistant a)) :
    ∀ id ∈ leadingResultIds (l.drop (i + 1)), id ∈ callIds a := by
  induction l generalizing st i with
  | nil => simp at hi
  | cons m l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simpa using Attached.leading h
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨st', h'⟩ := h.tail
      simpa using ih h' hi

theorem NodupRuns.run_nodup {l : List LeanAgent.Message} (h : NodupRuns l) {i : Nat} {a : AssistantMessage}
    (hi : l[i]? = some (LeanAgent.Message.assistant a)) : (leadingResultIds (l.drop (i + 1))).Nodup := by
  induction l generalizing i with
  | nil => simp at hi
  | cons m l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simpa using h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have hrest : NodupRuns l := by cases m <;> first | exact h.2 | exact h
      simpa using ih hrest hi

/-- Where a tool result in an attached list comes from: an earlier assistant message with a
matching call and only tool results in between, or (inside a run that started before the list)
the open assistant `st`. -/
theorem Attached.result_source {st : Option AssistantMessage} {l : List LeanAgent.Message} (h : Attached st l)
    {j : Nat} {r : ToolResultMessage} (hj : l[j]? = some (LeanAgent.Message.toolResult r)) :
    (∃ (i : Nat) (a : AssistantMessage), i < j ∧ l[i]? = some (LeanAgent.Message.assistant a) ∧
        r.toolCallId ∈ callIds a ∧ ∀ k : Nat, i < k → k < j → ∃ r', l[k]? = some (LeanAgent.Message.toolResult r')) ∨
      (∃ a, st = some a ∧ r.toolCallId ∈ callIds a ∧
        ∀ k : Nat, k < j → ∃ r', l[k]? = some (LeanAgent.Message.toolResult r')) := by
  induction l generalizing st j with
  | nil => simp at hj
  | cons m l ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      cases st with
      | none => exact absurd h id
      | some a => exact Or.inr ⟨a, rfl, h.1, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have shift : ∀ {st'}, Attached st' l →
          (∃ (i : Nat) (a : AssistantMessage), i < j ∧ l[i]? = some (LeanAgent.Message.assistant a) ∧
            r.toolCallId ∈ callIds a ∧ ∀ k : Nat, i < k → k < j → ∃ r', l[k]? = some (LeanAgent.Message.toolResult r')) →
          ∃ (i : Nat) (a : AssistantMessage), i < j + 1 ∧ (m :: l)[i]? = some (LeanAgent.Message.assistant a) ∧
            r.toolCallId ∈ callIds a ∧
            ∀ k : Nat, i < k → k < j + 1 → ∃ r', (m :: l)[k]? = some (LeanAgent.Message.toolResult r') := by
        intro st' _ ⟨i, a, hij, hi, hid, hk⟩
        refine ⟨i + 1, a, by omega, by simpa using hi, hid, ?_⟩
        intro k hk1 hk2
        cases k with
        | zero => omega
        | succ k => simpa using hk k (by omega) (by omega)
      cases m with
      | assistant a' =>
        rcases ih (st := some a') h hj with hl | ⟨a, hst, hid, hk⟩
        · exact Or.inl (shift h hl)
        · cases hst
          refine Or.inl ⟨0, a', by omega, rfl, hid, ?_⟩
          intro k hk1 hk2
          cases k with
          | zero => omega
          | succ k => simpa using hk k (by omega)
      | toolResult r0 =>
        cases st with
        | none => exact absurd h id
        | some a0 =>
          rcases ih (st := some a0) h.2 hj with hl | ⟨a, hst, hid, hk⟩
          · exact Or.inl (shift h.2 hl)
          · refine Or.inr ⟨a, hst, hid, ?_⟩
            intro k hk1
            cases k with
            | zero => exact ⟨r0, rfl⟩
            | succ k => simpa using hk k (by omega)
      | system s =>
        have h' : Attached none l := by cases st <;> exact h
        rcases ih h' hj with hl | ⟨a, hst, _⟩
        · exact Or.inl (shift h' hl)
        · cases hst
      | user c t =>
        have h' : Attached none l := by cases st <;> exact h
        rcases ih h' hj with hl | ⟨a, hst, _⟩
        · exact Or.inl (shift h' hl)
        · cases hst

theorem mem_callIds {a : AssistantMessage} {id name : String} {args : Lean.Json}
    {err : Option String} (h : Content.toolCall id name args err ∈ a.content) : id ∈ callIds a := by
  simp only [callIds, AssistantMessage.toolCallInfos, Array.toList_filterMap, List.mem_map,
    List.mem_filterMap]
  exact ⟨_, ⟨_, Array.mem_def.mp h, rfl⟩, rfl⟩

theorem exists_toolCall_of_mem_callIds {a : AssistantMessage} {id : String} (h : id ∈ callIds a) :
    ∃ (name : String) (args : Lean.Json) (err : Option String), Content.toolCall id name args err ∈ a.content := by
  simp only [callIds, AssistantMessage.toolCallInfos, Array.toList_filterMap, List.mem_map,
    List.mem_filterMap] at h
  obtain ⟨c, ⟨b, hb, hbc⟩, rfl⟩ := h
  cases b with
  | toolCall id' name args err =>
    simp only [Option.some.injEq] at hbc
    subst hbc
    exact ⟨name, args, err, Array.mem_def.mpr hb⟩
  | text => simp at hbc
  | thinking => simp at hbc
  | image => simp at hbc

end LeanAgentProofs.Transcript

namespace LeanAgentProofs
open LeanAgent Transcript

/-! ## Main theorems -/

/-- **Every tool call is answered.** In the transcript that `transformMessages` hands to a
provider, every tool call of every assistant message is followed by a result with the same id,
and only tool results lie between the call and that result. This holds for every input
transcript, model, id normalizer and timestamp. -/
theorem transformMessages_toolCall_answered (messages : Array LeanAgent.Message) (model : Model)
    (normalize : String → String) (now : Nat) (i : Nat) (a : AssistantMessage)
    (hi : (transformMessages messages model normalize now)[i]? = some (LeanAgent.Message.assistant a))
    (id name : String) (args : Lean.Json) (err : Option String)
    (hcall : Content.toolCall id name args err ∈ a.content) :
    ∃ (j : Nat) (r : ToolResultMessage), i < j ∧ (transformMessages messages model normalize now)[j]? = some (LeanAgent.Message.toolResult r) ∧
      r.toolCallId = id ∧
      ∀ k : Nat, i < k → k < j →
        ∃ r', (transformMessages messages model normalize now)[k]? = some (LeanAgent.Message.toolResult r') := by
  have hp := (transformMessages_good_list messages model normalize now).1.1
  have := hp.answered (i := i) (by simpa using hi) (mem_callIds hcall)
  simpa using this

/-- **Every tool result answers a call.** Every tool result in the output of
`transformMessages` follows an assistant message with a tool call of the same id, with only
tool results in between. -/
theorem transformMessages_result_has_call (messages : Array LeanAgent.Message) (model : Model)
    (normalize : String → String) (now : Nat) (j : Nat) (r : ToolResultMessage)
    (hj : (transformMessages messages model normalize now)[j]? = some (LeanAgent.Message.toolResult r)) :
    ∃ (i : Nat) (a : AssistantMessage) (name : String) (args : Lean.Json) (err : Option String), i < j ∧
      (transformMessages messages model normalize now)[i]? = some (LeanAgent.Message.assistant a) ∧
      Content.toolCall r.toolCallId name args err ∈ a.content ∧
      ∀ k : Nat, i < k → k < j →
        ∃ r', (transformMessages messages model normalize now)[k]? = some (LeanAgent.Message.toolResult r') := by
  have ha := (transformMessages_good_list messages model normalize now).1.2.1
  rcases ha.result_source (j := j) (r := r) (by simpa using hj) with ⟨i, a, hij, hi, hid, hk⟩ | ⟨a, hst, _⟩
  · obtain ⟨name, args, err, hc⟩ := exists_toolCall_of_mem_callIds hid
    exact ⟨i, a, name, args, err, hij, by simpa using hi, hc, fun k h1 h2 => by simpa using hk k h1 h2⟩
  · cases hst

/-- **Exactly one result per call.** In the output of `transformMessages`, the run of tool
results directly after an assistant message holds exactly one result for each of its call ids,
and no result for any other id. -/
theorem transformMessages_exactly_one_result (messages : Array LeanAgent.Message) (model : Model)
    (normalize : String → String) (now : Nat) (i : Nat) (a : AssistantMessage)
    (hi : (transformMessages messages model normalize now)[i]? = some (LeanAgent.Message.assistant a)) :
    (∀ (id name : String) (args : Lean.Json) (err : Option String),
      Content.toolCall id name args err ∈ a.content →
        (leadingResultIds ((transformMessages messages model normalize now).toList.drop (i + 1))).count id = 1) ∧
    (∀ id ∈ leadingResultIds ((transformMessages messages model normalize now).toList.drop (i + 1)),
      ∃ (name : String) (args : Lean.Json) (err : Option String), Content.toolCall id name args err ∈ a.content) := by
  obtain ⟨⟨hp, ha, hn⟩, -⟩ := transformMessages_good_list messages model normalize now
  have hi' : (transformMessages messages model normalize now).toList[i]? = some (LeanAgent.Message.assistant a) := by
    simpa using hi
  refine ⟨?_, ?_⟩
  · intro id name args err hc
    rw [(hn.run_nodup hi').count, if_pos (hp.run_mem hi' (mem_callIds hc))]
  · intro id hid
    exact exists_toolCall_of_mem_callIds (ha.run_ids hi' id hid)

/-- **Failed turns are not replayed.** No assistant message in the output of
`transformMessages` has stop reason `error` or `aborted`. -/
theorem transformMessages_no_failed_turns (messages : Array LeanAgent.Message) (model : Model)
    (normalize : String → String) (now : Nat) (i : Nat) (a : AssistantMessage)
    (hi : (transformMessages messages model normalize now)[i]? = some (LeanAgent.Message.assistant a)) :
    a.stopReason ≠ .error ∧ a.stopReason ≠ .aborted := by
  apply (transformMessages_good_list messages model normalize now).2 a
  exact List.mem_of_getElem? (by simpa using hi)

end LeanAgentProofs

namespace LeanAgentProofs.Transcript
open LeanAgent

/-! ## Regression inputs -/

/-- A user prompt, an errored assistant turn that issued call `t1`, and a result for `t1`. -/
def orphanInput : Array LeanAgent.Message :=
  #[.user #[.text "hi"],
    .assistant { content := #[.toolCall "t1" "read" (Lean.Json.mkObj [])], stopReason := .error },
    .toolResult { toolCallId := "t1", toolName := "read" }]

/-- A user prompt, a call `t1`, and two results for `t1`. -/
def duplicateInput : Array LeanAgent.Message :=
  #[.user #[.text "hi"],
    .assistant { content := #[.toolCall "t1" "read" (Lean.Json.mkObj [])], stopReason := .toolUse },
    .toolResult { toolCallId := "t1", toolName := "read" },
    .toolResult { toolCallId := "t1", toolName := "read" }]

/-- Any catalog model; the examples do not depend on it. -/
def exampleModel : Model := { id := "m" }

/-- The id of a tool result, if the message is one. -/
def resultId? : Option LeanAgent.Message → Option String
  | some (LeanAgent.Message.toolResult r) => some r.toolCallId
  | _ => none

end LeanAgentProofs.Transcript

namespace LeanAgentProofs
open LeanAgent Transcript

/-! ## Regression facts: orphan and duplicate results are dropped -/

/-- **Orphan results are dropped.** The errored turn is dropped, and so is its tool result,
which no longer answers any call: only the user message remains. -/
theorem transformMessages_drops_orphan_result :
    (transformMessages orphanInput exampleModel).map LeanAgent.Message.role = #["user"] := by
  decide +kernel

/-- **Duplicate results are dropped.** Of two results for call `t1`, only the first is kept. -/
theorem transformMessages_drops_duplicate_result :
    (transformMessages duplicateInput exampleModel).map LeanAgent.Message.role = #["user", "assistant", "toolResult"] ∧
      resultId? (transformMessages duplicateInput exampleModel)[2]? = some "t1" := by
  decide +kernel

end LeanAgentProofs
