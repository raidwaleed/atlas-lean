/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion
import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the hardness of single-machine chains with time lags and total completion time

The reduction from SAT makes the scheduling problem NP-hard, and NP-complete together with its
membership in NP. It sends satisfiable formulas, and only those, to yes-instances, so it reaches
both answers.
-/

namespace CSLibExtTest.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion

example : NPComplete singleMachineChainsTimeLagsTotalCompletionDec :=
  NPComplete.mk singleMachineChainsTimeLagsTotalCompletion_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_singleMachineChainsTimeLagsTotalCompletion)

-- The image of a formula is a yes-instance exactly when the formula is satisfiable.
private theorem reduction_spec : ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ φ : CNF,
    singleMachineChainsTimeLagsTotalCompletionDec (F (encodeCNF φ)) = true ↔ CNFSat φ := by
  obtain ⟨F, hF, h⟩ := satDec_polyManyOneRed_singleMachineChainsTimeLagsTotalCompletion
  exact ⟨F, hF, fun φ => by rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]⟩

-- A satisfiable formula yields an instance with a schedule within its bound, and an
-- unsatisfiable one, here with an empty clause, yields a rejected bit string.
example : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    (∃ i, bitDecode (F (encodeCNF [])) = some i ∧ WellFormed i ∧
      SingleMachineChainsTimeLagsTotalCompletionFeasible i) ∧
    singleMachineChainsTimeLagsTotalCompletionDec (F (encodeCNF [[]])) = false := by
  obtain ⟨F, hF, h⟩ := reduction_spec
  refine ⟨F, hF, ?_, ?_⟩
  · have hy := (h []).mpr (by simp [CNFSat])
    unfold singleMachineChainsTimeLagsTotalCompletionDec at hy
    split at hy
    · next i hi =>
      simp only [decide_eq_true_eq] at hy
      exact ⟨i, hi, hy⟩
    · exact absurd hy Bool.false_ne_true
  · rw [Bool.eq_false_iff, ne_eq, h]
    simp [CNFSat]

end CSLibExtTest.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion
