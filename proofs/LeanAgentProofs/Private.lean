-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import Lean

/-! `private% Mod Name` refers to the private definition `Name` of module `Mod`, so proofs can
state and unfold the small private helpers of `LeanAgent` without changing `LeanAgent`. -/
namespace LeanAgentProofs
open Lean Elab Term Meta

/-- The private constant `n` declared in module `m`, e.g. `private% LeanAgent.Compaction LeanAgent.isCutRole`. -/
syntax (name := privateConst) "private% " ident ident : term

@[term_elab privateConst] def elabPrivateConst : TermElab := fun stx _ => do
  let m := stx[1].getId
  let n := stx[2].getId
  let full := mkPrivateNameCore m n
  unless (← getEnv).contains full do throwError "unknown private constant {n} in {m}"
  mkConstWithFreshMVarLevels full

end LeanAgentProofs
