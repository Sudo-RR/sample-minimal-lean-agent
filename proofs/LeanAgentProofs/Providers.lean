-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent

/-! Request helpers shared by the providers (`LeanAgent/Providers/Common.lean`): the output-token cap
and header merging. -/
namespace LeanAgentProofs
open LeanAgent

/-! ## `clampMaxTokens` -/

/-- The output cap is at least one token whenever the caller asked for at least one. -/
theorem clampMaxTokens_pos (model : Model) (messages : Array LeanAgent.Message) (maxTokens : Nat)
    (h : 0 < maxTokens) : 1 ≤ clampMaxTokens model messages maxTokens := by
  unfold clampMaxTokens
  dsimp only
  split
  · omega
  · split <;> omega

/-- For a model with a known context window, the cap never exceeds the requested one. -/
theorem clampMaxTokens_le (model : Model) (messages : Array LeanAgent.Message) (maxTokens : Nat)
    (h : model.contextWindow ≠ 0) : clampMaxTokens model messages maxTokens ≤ maxTokens := by
  unfold clampMaxTokens
  dsimp only
  split
  · simp_all
  · split <;> omega

/-- When the estimated prompt leaves room, the estimated prompt plus the cap plus 4096 tokens
fits the context window. -/
theorem clampMaxTokens_fits (model : Model) (messages : Array LeanAgent.Message) (maxTokens : Nat)
    (h : estimateContextTokens messages + 4096 < model.contextWindow) :
    estimateContextTokens messages + clampMaxTokens model messages maxTokens + 4096 ≤ model.contextWindow := by
  unfold clampMaxTokens
  generalize estimateContextTokens messages = input at *
  dsimp only
  split
  · simp_all
  · split <;> omega

/-! ## `mergeHeaders` -/

namespace Providers

/-- One `mergeHeaders` step: drop headers with the same name, ignoring case, then append. -/
def headerStep (acc : Array (String × String)) (h : String × String) : Array (String × String) :=
  (acc.filter (·.1.toLower != h.1.toLower)).push h

theorem mergeHeaders_eq (layers : List (Array (String × String))) :
    mergeHeaders layers = (layers.flatMap (·.toList)).foldl headerStep #[] := by
  unfold mergeHeaders
  generalize (#[] : Array (String × String)) = acc
  induction layers generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append]
    rw [ih]
    congr 1
    rw [← Array.foldl_toList]
    rfl

theorem headerStep_nodup (acc : Array (String × String)) (h : String × String)
    (hacc : (acc.toList.map (·.1.toLower)).Nodup) :
    ((headerStep acc h).toList.map (·.1.toLower)).Nodup := by
  simp only [headerStep, Array.toList_push, Array.toList_filter, List.map_append, List.map_cons, List.map_nil]
  rw [List.nodup_append]
  refine ⟨(hacc.sublist (List.Sublist.map _ (List.filter_sublist))), by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at ha
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := ha
  exact hx

theorem mem_foldl_headerStep (hs : List (String × String)) (acc : Array (String × String))
    (x : String × String) (hx : x ∈ acc) (hlater : ∀ h ∈ hs, h.1.toLower ≠ x.1.toLower) :
    x ∈ hs.foldl headerStep acc := by
  induction hs generalizing acc with
  | nil => exact hx
  | cons h hs ih =>
    apply ih
    · simp only [headerStep, Array.mem_push, Array.mem_filter, bne_iff_ne, ne_eq]
      exact Or.inl ⟨hx, fun e => hlater h (by simp) e.symm⟩
    · intro h' hh'; exact hlater h' (by simp [hh'])

end Providers

open Providers

/-- No two merged headers have names that differ only in case. -/
theorem mergeHeaders_nodup (layers : List (Array (String × String))) :
    ((mergeHeaders layers).toList.map (·.1.toLower)).Nodup := by
  rw [mergeHeaders_eq]
  generalize layers.flatMap (·.toList) = hs
  suffices ∀ acc : Array (String × String), (acc.toList.map (·.1.toLower)).Nodup →
      ((hs.foldl headerStep acc).toList.map (·.1.toLower)).Nodup from this #[] (by simp)
  induction hs with
  | nil => intro acc h; exact h
  | cons h hs ih => intro acc hacc; exact ih _ (headerStep_nodup acc h hacc)

/-- The last header given for a name, ignoring case, is the one sent, so a later layer (such as
the caller's `headers` option) overrides an earlier default. -/
theorem mergeHeaders_last_wins (layers : List (Array (String × String))) (pre post : List (String × String))
    (k v : String) (hsplit : layers.flatMap (·.toList) = pre ++ (k, v) :: post)
    (hlater : ∀ h ∈ post, h.1.toLower ≠ k.toLower) : (k, v) ∈ mergeHeaders layers := by
  rw [mergeHeaders_eq, hsplit, List.foldl_append, List.foldl_cons]
  exact mem_foldl_headerStep post _ (k, v) (by simp [headerStep]) hlater

/-- Every merged header was given by some layer. -/
theorem mergeHeaders_sound (layers : List (Array (String × String))) (x : String × String)
    (hx : x ∈ mergeHeaders layers) : x ∈ layers.flatMap (·.toList) := by
  rw [mergeHeaders_eq] at hx
  suffices ∀ (hs : List (String × String)) (acc : Array (String × String)),
      (∀ y ∈ acc, y ∈ layers.flatMap (·.toList)) → (∀ h ∈ hs, h ∈ layers.flatMap (·.toList)) →
      ∀ y ∈ hs.foldl headerStep acc, y ∈ layers.flatMap (·.toList) from
    this _ #[] (by simp) (fun _ h => h) x hx
  intro hs
  induction hs with
  | nil => intro acc hacc _; exact hacc
  | cons h hs ih =>
    intro acc hacc hall
    apply ih
    · intro y hy
      simp only [headerStep, Array.mem_push, Array.mem_filter] at hy
      rcases hy with ⟨hy, _⟩ | rfl
      · exact hacc y hy
      · exact hall _ (by simp)
    · intro h' hh'; exact hall h' (by simp [hh'])

end LeanAgentProofs
