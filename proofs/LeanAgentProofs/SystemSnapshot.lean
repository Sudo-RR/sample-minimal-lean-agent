-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent
import LeanAgentProofs.Session

/-! # The compaction snapshot keeps the system prompt

A compaction entry stores the current system state as one system message,
`currentSystemSnapshot`, and the context after the compaction starts from it. The stored message
reads back from JSON unchanged, and replaying it gives the same sections, the same tools, and the
same rendered prompt as replaying the transcript it was taken from. So the run after a compaction
sees its sections as current, and `promptUpdate` sends no section again. -/

namespace LeanAgentProofs
open LeanAgent

namespace Snapshot

/-! ## Loops as folds -/

theorem forIn_id_yield {α β : Type} (xs : Array α) (init : β) (f : α → β → Id (ForInStep β)) (g : β → α → β)
    (h : ∀ a b, f a b = pure (.yield (g b a))) : forIn xs init f = pure (xs.foldl g init) := by
  have : f = fun a b => pure (.yield (g b a)) := by funext a b; exact h a b
  subst this; exact Array.forIn_pure_yield_eq_foldl _ _

/-- Replace the element with `x`'s key, or append `x`: the update both replays make. -/
def upsert {α : Type} (key : α → String) (out : Array α) (x : α) : Array α :=
  match out.findIdx? (fun y => key y == key x) with
  | some i => out.set! i x
  | none => out.push x

/-- One section update of `currentSections`. -/
def secStep (out : Array (String × String)) : String × Option String → Array (String × String)
  | (k, some text) => upsert Prod.fst out (k, text)
  | (k, none) => out.filter (·.fst != k)

/-- One message of `currentSections`. -/
def secMsg (out : Array (String × String)) : Message → Array (String × String)
  | .system s => s.sections.foldl secStep out
  | _ => out

/-- One message of `currentTools`: removals, then additions. -/
def toolMsg (out : Array Tool) : Message → Array Tool
  | .system s => s.toolsAdded.foldl (upsert Tool.name) (s.toolsRemoved.foldl (fun o n => o.filter (·.name != n)) out)
  | _ => out

theorem currentSections_eq (msgs : Array Message) : currentSections msgs = msgs.foldl secMsg #[] := by
  unfold currentSections
  simp only [Id.run]
  rw [forIn_id_yield msgs #[] _ secMsg]
  · rfl
  intro m out
  cases m with
  | system s =>
    simp only [secMsg]
    rw [forIn_id_yield s.sections out _ secStep]
    · rfl
    intro x o
    obtain ⟨k, v⟩ := x
    cases v with
    | some t => simp only [secStep, upsert]; cases o.findIdx? (·.fst == k) <;> rfl
    | none => rfl
  | _ => rfl

theorem currentTools_eq (msgs : Array Message) : currentTools msgs = msgs.foldl toolMsg #[] := by
  unfold currentTools
  simp only [Id.run]
  rw [forIn_id_yield msgs #[] _ toolMsg]
  · rfl
  intro m out
  cases m with
  | system s =>
    simp only [toolMsg]
    rw [forIn_id_yield s.toolsRemoved out _ (fun o n => o.filter (·.name != n))]
    · simp only [bind_pure_comp, map_pure, pure_bind]
      rw [forIn_id_yield s.toolsAdded _ _ (upsert Tool.name)]
      · rfl
      intro t o
      simp only [upsert]; cases o.findIdx? (·.name == t.name) <;> rfl
    intro n o
    rfl
  | _ => rfl

/-! ## Distinct keys -/

/-- The keys of an array have no repeats. -/
def KeysNodup {α : Type} (key : α → String) (xs : Array α) : Prop := (xs.toList.map key).Nodup

theorem keysNodup_upsert {α : Type} (key : α → String) (out : Array α) (x : α) (h : KeysNodup key out) :
    KeysNodup key (upsert key out x) := by
  unfold upsert
  split
  · rename_i i hi
    obtain ⟨hlt, hk, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hk : key out[i] = key x := by simpa using hk
    unfold KeysNodup at h ⊢
    have : (out.set! i x).toList.map key = out.toList.map key := by
      simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]
      rw [← hk]
      have hl : i < (out.toList.map key).length := by simpa using hlt
      simpa using List.set_getElem_self hl
    rw [this]; exact h
  · rename_i hn
    have hnot : ∀ y ∈ out, key y ≠ key x := by
      intro y hy hyx
      have := (Array.findIdx?_eq_none_iff.mp hn) y hy
      simp [hyx] at this
    unfold KeysNodup at h ⊢
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact hnot y (by simpa using hy)

theorem keysNodup_filter {α : Type} (key : α → String) (out : Array α) (p : α → Bool) (h : KeysNodup key out) :
    KeysNodup key (out.filter p) := by
  unfold KeysNodup at h ⊢
  rw [Array.toList_filter]
  exact h.sublist ((List.filter_sublist).map key)

theorem keysNodup_foldl {α β : Type} (key : α → String) (step : Array α → β → Array α)
    (hstep : ∀ out b, KeysNodup key out → KeysNodup key (step out b)) (xs : Array β) (out : Array α)
    (h : KeysNodup key out) : KeysNodup key (xs.foldl step out) := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing out with
  | nil => exact h
  | cons b bs ih => exact ih _ (hstep out b h)

theorem currentSections_nodup (msgs : Array Message) : KeysNodup Prod.fst (currentSections msgs) := by
  rw [currentSections_eq]
  refine keysNodup_foldl Prod.fst secMsg ?_ msgs #[] (by simp [KeysNodup])
  intro out m h
  cases m with
  | system s =>
    refine keysNodup_foldl Prod.fst secStep ?_ s.sections out h
    intro o x ho
    obtain ⟨k, v⟩ := x
    cases v with
    | some t => exact keysNodup_upsert Prod.fst o (k, t) ho
    | none => exact keysNodup_filter Prod.fst o _ ho
  | _ => exact h

theorem currentTools_nodup (msgs : Array Message) : KeysNodup Tool.name (currentTools msgs) := by
  rw [currentTools_eq]
  refine keysNodup_foldl Tool.name toolMsg ?_ msgs #[] (by simp [KeysNodup])
  intro out m h
  cases m with
  | system s =>
    refine keysNodup_foldl Tool.name (upsert Tool.name) (fun o x ho => keysNodup_upsert Tool.name o x ho) _ _ ?_
    exact keysNodup_foldl Tool.name _ (fun o n ho => keysNodup_filter Tool.name o _ ho) _ out h
  | _ => exact h

/-! ## Replaying a key-distinct list from scratch gives it back -/

theorem foldl_upsert_fresh {α : Type} (key : α → String) (L : List α) (out : Array α)
    (hL : (L.map key).Nodup) (hd : ∀ x ∈ L, ∀ y ∈ out, key y ≠ key x) :
    L.foldl (upsert key) out = out ++ L.toArray := by
  induction L generalizing out with
  | nil => simp
  | cons x xs ih =>
    have hnone : out.findIdx? (fun y => key y == key x) = none := by
      rw [Array.findIdx?_eq_none_iff]
      intro y hy
      simpa using hd x (List.mem_cons_self) y hy
    simp only [List.foldl_cons, upsert, hnone]
    have hxs : (xs.map key).Nodup := (List.nodup_cons.mp (by simpa using hL)).2
    have hx : key x ∉ xs.map key := (List.nodup_cons.mp (by simpa using hL)).1
    rw [ih (out.push x) hxs]
    · simp
    intro z hz y hy
    rcases Array.mem_push.mp hy with hy | rfl
    · exact hd z (List.mem_cons_of_mem _ hz) y hy
    · intro hxz; exact hx (hxz ▸ List.mem_map_of_mem hz)

end Snapshot
open Snapshot

/-! ## The snapshot -/

/-- Replaying the snapshot alone gives the transcript's sections, in their order. -/
theorem currentSystemSnapshot_sections (msgs : Array Message) (sys : SystemMessage)
    (h : currentSystemSnapshot msgs = some sys) : currentSections #[.system sys] = currentSections msgs := by
  unfold currentSystemSnapshot at h
  dsimp only at h
  split at h
  · cases h
  cases h
  rw [currentSections_eq #[_], ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, secMsg]
  rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
  have hstep : (fun o (p : String × String) => secStep o (p.fst, some p.snd)) = upsert Prod.fst := by
    funext o p; rfl
  rw [hstep, foldl_upsert_fresh Prod.fst _ #[] (currentSections_nodup msgs) (by simp)]
  simp

/-- Replaying the snapshot alone gives the transcript's tools. -/
theorem currentSystemSnapshot_tools (msgs : Array Message) (sys : SystemMessage)
    (h : currentSystemSnapshot msgs = some sys) : currentTools #[.system sys] = currentTools msgs := by
  unfold currentSystemSnapshot at h
  dsimp only at h
  split at h
  · cases h
  cases h
  rw [currentTools_eq #[_], ← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, toolMsg, Array.foldl_empty]
  rw [← Array.foldl_toList, foldl_upsert_fresh Tool.name _ #[] (currentTools_nodup msgs) (by simp)]
  simp

/-! ## The rendered prompt -/

namespace Snapshot

/-- Joining a joined list joins the concatenation. -/
theorem intercalate_nested (s : String) (c l : List String) (hc : c ≠ []) :
    s.intercalate (s.intercalate c :: l) = s.intercalate (c ++ l) := by
  cases l with
  | nil => simp [String.intercalate_singleton]
  | cons x xs =>
    rw [String.intercalate_cons_of_ne_nil (by simp), String.intercalate_append_of_ne_nil hc (by simp)]

/-- A join of nonempty strings is empty only when there is nothing to join. -/
theorem intercalate_eq_empty (c : List String) (h : ∀ x ∈ c, x ≠ "") : "\n\n".intercalate c = "" ↔ c = [] := by
  constructor
  · intro he
    match c, h, he with
    | [], _, _ => rfl
    | [x], h, he => exact absurd (by simpa [String.intercalate_singleton] using he) (h x (by simp))
    | x :: y :: ys, _, he =>
      rw [String.intercalate_cons_cons] at he
      have := congrArg String.length he
      simp at this
  · rintro rfl; rfl

def sysOf : Message → Option SystemMessage
  | .system s => some s
  | _ => none

/-- The nonempty base prompts, as both functions collect them. -/
def contentsOf (systems : Array SystemMessage) : Array String :=
  systems.filterMap fun s => if s.content.isEmpty then none else some s.content

/-- `currentSystemMessage` over its three inputs. -/
def render (systems : Array SystemMessage) (S : Array (String × String)) (T : Array Tool) : Option SystemMessage :=
  if systems.isEmpty && T.isEmpty then none
  else some { content := "\n\n".intercalate (contentsOf systems ++ (S.map (·.2)).filter (!·.isEmpty)).toList,
              toolsAdded := T, timestamp := (systems[0]?.map (·.timestamp)).getD 0 }

/-- `currentSystemSnapshot` over its three inputs. -/
def snapshotOf (systems : Array SystemMessage) (S : Array (String × String)) (T : Array Tool) : Option SystemMessage :=
  if systems.isEmpty && T.isEmpty then none
  else some { content := "\n\n".intercalate (contentsOf systems).toList, sections := S.map fun p => (p.1, some p.2),
              toolsAdded := T, timestamp := (systems[0]?.map (·.timestamp)).getD 0 }

theorem currentSystemMessage_eq_render (msgs : Array Message) :
    currentSystemMessage msgs = render (msgs.filterMap sysOf) (currentSections msgs) (currentTools msgs) := rfl

theorem currentSystemSnapshot_eq (msgs : Array Message) :
    currentSystemSnapshot msgs = snapshotOf (msgs.filterMap sysOf) (currentSections msgs) (currentTools msgs) := rfl

theorem contentsOf_ne_empty (systems : Array SystemMessage) : ∀ x ∈ (contentsOf systems).toList, x ≠ "" := by
  intro x hx
  simp only [contentsOf, Array.mem_toList_iff, Array.mem_filterMap] at hx
  obtain ⟨s, -, hs⟩ := hx
  split at hs
  · cases hs
  · rename_i hne; cases hs; intro he; exact hne (String.isEmpty_iff.mpr he)

end Snapshot

/-- The snapshot renders as the transcript does: same text, same tools, same timestamp. -/
theorem currentSystemSnapshot_render (msgs : Array Message) (sys : SystemMessage)
    (h : currentSystemSnapshot msgs = some sys) : currentSystemMessage #[.system sys] = currentSystemMessage msgs := by
  rw [currentSystemMessage_eq_render, currentSystemMessage_eq_render,
    currentSystemSnapshot_sections msgs sys h, currentSystemSnapshot_tools msgs sys h]
  rw [currentSystemSnapshot_eq] at h
  have hsys : (#[Message.system sys]).filterMap sysOf = #[sys] := by simp [sysOf]
  rw [hsys]
  have hC := contentsOf_ne_empty (msgs.filterMap sysOf)
  generalize msgs.filterMap sysOf = systems at h hC ⊢
  generalize currentSections msgs = S at h ⊢
  generalize currentTools msgs = T at h ⊢
  unfold snapshotOf at h
  split at h
  · cases h
  rename_i hne
  cases h
  unfold render
  simp only [hne, List.isEmpty_toArray, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, if_false,
    Option.some.injEq, List.getElem?_toArray, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
  congr 1
  generalize contentsOf systems = C at hC ⊢
  simp only [contentsOf, List.filterMap_toArray, List.filterMap_cons, List.filterMap_nil]
  by_cases hc : C.toList = []
  · have : C = #[] := by simpa using hc
    subst this; simp
  · have hne : ("\n\n".intercalate C.toList).isEmpty = false := by
      cases he : ("\n\n".intercalate C.toList).isEmpty
      · rfl
      · exact absurd ((intercalate_eq_empty _ hC).mp (String.isEmpty_iff.mp he)) hc
    simp only [hne, Bool.false_eq_true, if_false, Array.toList_append]
    rw [List.singleton_append, intercalate_nested _ _ _ hc]

/-! ## The context after a compaction

`contextEntries` keeps the compaction entry, then the kept entries without their system messages,
so the context starts with the stored snapshot (timestamp 0), the summary, and kept messages that
are not system messages. Those add nothing to the replay. -/

namespace Snapshot

theorem foldl_nonsystem {β : Type} (f : β → Message → β) (hf : ∀ b m, sysOf m = none → f b m = b)
    (rest : Array Message) (hrest : ∀ m ∈ rest, sysOf m = none) (b : β) : rest.foldl f b = b := by
  rw [← Array.foldl_toList]
  have hl : ∀ m ∈ rest.toList, sysOf m = none := fun m hm => hrest m (Array.mem_toList_iff.mp hm)
  generalize rest.toList = L at hl
  induction L generalizing b with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons, hf b m (hl m List.mem_cons_self)]
    exact ih b (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem secMsg_nonsystem (b : Array (String × String)) (m : Message) (hm : sysOf m = none) : secMsg b m = b := by
  cases m <;> first | rfl | cases hm

theorem toolMsg_nonsystem (b : Array Tool) (m : Message) (hm : sysOf m = none) : toolMsg b m = b := by
  cases m <;> first | rfl | cases hm

end Snapshot

/-- After a compaction, the context replays to the sections and tools it had before. -/
theorem currentSystemSnapshot_context (msgs : Array Message) (sys : SystemMessage) (t : Nat) (rest : Array Message)
    (h : currentSystemSnapshot msgs = some sys) (hrest : ∀ m ∈ rest, m.role ≠ "system") :
    currentSections (#[.system { sys with timestamp := t }] ++ rest) = currentSections msgs ∧
    currentTools (#[.system { sys with timestamp := t }] ++ rest) = currentTools msgs := by
  replace hrest : ∀ m ∈ rest, sysOf m = none := by
    intro m hm; cases m with
    | system => exact absurd rfl (hrest _ hm)
    | _ => rfl
  constructor
  · rw [← currentSystemSnapshot_sections msgs sys h, currentSections_eq, currentSections_eq, Array.foldl_append,
      foldl_nonsystem secMsg secMsg_nonsystem rest hrest]
    rfl
  · rw [← currentSystemSnapshot_tools msgs sys h, currentTools_eq, currentTools_eq, Array.foldl_append,
      foldl_nonsystem toolMsg toolMsg_nonsystem rest hrest]
    rfl

/-- The stored snapshot, with any timestamp, reads back from its session JSON unchanged. -/
theorem currentSystemSnapshot_stored (msgs : Array Message) (sys : SystemMessage) (t : Nat)
    (h : currentSystemSnapshot msgs = some sys) :
    Message.ofJson? (Lean.toJson (Message.system { sys with timestamp := t })) = some (.system { sys with timestamp := t }) := by
  apply Message.ofJson_system
  rw [currentSystemSnapshot_eq] at h
  unfold snapshotOf at h
  split at h
  · cases h
  cases h
  have := currentSections_nodup msgs
  unfold KeysNodup at this
  simpa [Function.comp_def] using this

end LeanAgentProofs
