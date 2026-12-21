-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent

/-! Tool-call arguments, ids, and batch termination: `parseToolArguments`
(`LeanAgent/Providers/Common.lean`), `validateToolArguments` (`LeanAgent/Validate.lean`), `normalizeToolCallId`
(`LeanAgent/Transcript.lean`), and `shouldTerminateToolBatch` (`LeanAgent/Loop.lean`). -/
namespace LeanAgentProofs
open LeanAgent Lean

/-! ## Arguments -/

/-- Parsed tool arguments are always a JSON object. -/
theorem parseToolArguments_obj (text : String) : ∃ kvs, (parseToolArguments text).1 = .obj kvs := by
  unfold parseToolArguments
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

/-- No `argumentsError` is set exactly when the text is blank or parses to a JSON object. -/
theorem parseToolArguments_error_iff (text : String) :
    (parseToolArguments text).2 = none ↔
      text.trimAscii.isEmpty = true ∨ ∃ kvs, Json.parse text = .ok (.obj kvs) := by
  unfold parseToolArguments
  split
  · simp_all
  · split <;> simp_all

/-- A call that carries an `argumentsError` fails validation, whatever the schema. -/
theorem validateToolArguments_argumentsError (tool : Tool) (name : String) (args : Json) (err : String) :
    validateToolArguments tool name args (some err) =
      .error s!"Invalid arguments for tool \"{name}\": {err}" := rfl

/-- Argument text that is not blank and not a JSON object never passes validation. -/
theorem parseToolArguments_rejected (tool : Tool) (name text : String)
    (h : (parseToolArguments text).2.isSome = true) :
    ∃ msg, validateToolArguments tool name (parseToolArguments text).1 (parseToolArguments text).2 = .error msg := by
  obtain ⟨err, herr⟩ := Option.isSome_iff_exists.1 h
  rw [herr]
  exact ⟨_, rfl⟩

/-! ## Tool-call ids -/

/-- Bedrock's tool-use id alphabet, `[a-zA-Z0-9_-]` (`Char.isAlphanum` is ASCII-only). -/
def bedrockIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-'

theorem normalizeToolCallId_length (id : String) : (normalizeToolCallId id).length ≤ 64 := by
  unfold normalizeToolCallId
  dsimp only
  split
  · rw [← String.length_toList]
    simp only [String.toList_copy_take, String.Slice.toString, List.length_take]
    omega
  · omega

theorem normalizeToolCallId_chars (id : String) :
    ∀ c ∈ (normalizeToolCallId id).toList, bedrockIdChar c = true := by
  unfold normalizeToolCallId
  dsimp only
  have : ∀ c ∈ (id.map fun c => if (c.isAlphanum || c == '_' || c == '-') = true then c else '_').toList,
      bedrockIdChar c = true := by
    intro c hc
    simp only [String.toList_map, List.mem_map] at hc
    obtain ⟨d, _, rfl⟩ := hc
    unfold bedrockIdChar
    split <;> simp_all
  split
  · intro c hc
    simp only [String.Slice.toString, String.toList_copy_take] at hc
    exact this c (List.mem_of_mem_take hc)
  · exact this

/-- Ids that already satisfy Bedrock's rules are left unchanged. -/
theorem normalizeToolCallId_of_valid (id : String) (hchars : ∀ c ∈ id.toList, bedrockIdChar c = true)
    (hlen : id.length ≤ 64) : normalizeToolCallId id = id := by
  have hmap : (id.map fun c => if (c.isAlphanum || c == '_' || c == '-') = true then c else '_') = id := by
    rw [← String.toList_inj, String.toList_map]
    conv => rhs; rw [← List.map_id id.toList]
    apply List.map_congr_left
    intro c hc
    have := hchars c hc
    unfold bedrockIdChar at this
    simp [this]
  unfold normalizeToolCallId
  dsimp only
  rw [hmap]
  simp only [gt_iff_lt, ite_eq_right_iff]
  omega

/-! ## Batch termination -/

/-- A tool batch stops the run only if it is nonempty and every result asks to terminate. -/
theorem shouldTerminateToolBatch_iff (calls : Array FinalizedToolCall) :
    shouldTerminateToolBatch calls = true ↔ calls ≠ #[] ∧ ∀ c ∈ calls, c.result.terminate = true := by
  simp only [shouldTerminateToolBatch, Bool.and_eq_true, Bool.not_eq_true',
    Array.all_eq_true_iff_forall_mem]
  simp

end LeanAgentProofs
