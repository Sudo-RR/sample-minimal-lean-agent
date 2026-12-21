-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent

/-! Where an Amazon Bedrock bearer token can go (`LeanAgent/Bedrock.lean`). A model id can be an ARN that
names its region, the id can come from the stored model catalog, and the region becomes part of
the host name a request goes to. So `arnRegion` only returns a region name, and `bearerEndpoint`
only builds a host from one. -/
namespace LeanAgentProofs
open LeanAgent

/-- A region name is not empty and holds only lower-case ASCII letters, digits, and hyphens. None
of the characters that end or change a host name (`.`, `/`, `:`, `@`, `?`, `#`) is among them. -/
theorem isRegionName_chars (s : String) (h : isRegionName s = true) :
    s ≠ "" ∧ ∀ c ∈ s.toList, c.isLower = true ∨ c.isDigit = true ∨ c = '-' := by
  simp only [isRegionName, Bool.and_eq_true, Bool.not_eq_true', String.all_bool_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨?_, fun c hc => ?_⟩
  · intro hs
    simp [hs] at h
  · rcases h.2 c hc with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

/-- The region `arnRegion` takes from a model id is a region name, whatever the id. -/
theorem arnRegion_isRegionName (modelId region : String) (h : arnRegion modelId = some region) :
    isRegionName region = true := by
  unfold arnRegion at h
  split at h
  · split at h
    · simp_all
    · simp at h
  · simp at h

/-- Without a pinned endpoint, a bearer-token request goes to the regional Bedrock host of a
region name, or it is not sent. -/
theorem bearerEndpoint_regional (target : BedrockTarget) (region url : String)
    (hpin : target.endpoint = none) (h : bearerEndpoint target region = .ok url) :
    isRegionName region = true ∧ url = s!"https://bedrock-runtime.{region}.amazonaws.com" := by
  unfold bearerEndpoint at h
  rw [hpin] at h
  dsimp only at h
  split at h
  · rename_i hr
    exact ⟨hr, (Except.ok.inj h).symm⟩
  · simp at h

/-- A pinned endpoint is used as given. -/
theorem bearerEndpoint_pinned (target : BedrockTarget) (region endpoint : String)
    (hpin : target.endpoint = some endpoint) : bearerEndpoint target region = .ok endpoint := by
  unfold bearerEndpoint
  rw [hpin]

end LeanAgentProofs
