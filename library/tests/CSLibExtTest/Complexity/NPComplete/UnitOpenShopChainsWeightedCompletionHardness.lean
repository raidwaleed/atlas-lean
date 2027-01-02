/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests of the reduction from SAT to OPEN SHOP `O2|p_ij=1;chains|Σw_iC_i`

Schedules whose jobs run in pairs, the chains of item lists with and without a packing, and the
reduction on formulas and on malformed strings.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionHardness

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
  (ExactFourBin)
open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

-- With membership in NP, the reduction gives NP-completeness of the same decision problem.
example : NPComplete unitOpenShopChainsWeightedCompletionDec :=
  NPComplete.mk unitOpenShopChainsWeightedCompletion_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_unitOpenShopChainsWeightedCompletion)

/-! ### Pairs of jobs -/

-- Two jobs that exchange the machines have the least total completion time, `4`, and both
-- complete at time `2`.
example : IsUnitOpenShopSchedule 2 2 [] ![![0, 1], ![1, 0]] ∧
    ∑ j : Fin 2, (max (![0, 1] j) (![1, 0] j) + 1) = 2 * fullCost 2 1 := by
  refine ⟨⟨by decide, by decide, fun _ _ h => (List.not_mem_nil h).elim⟩, by decide⟩

/-! ### Packings -/

-- The four items fill the bin.
example : UnitOpenShopChainsWeightedCompletionFeasible
    (packedWeights 0 1 [1, 0, 0, 0], packedArcs 0 1 [1, 0, 0, 0], 2 * limit 0 (target 0 1)) :=
  (feasible_iff rfl rfl).mpr
    ((schedulable_iff rfl rfl).mpr ⟨fun _ => 0, by decide, by decide⟩)

-- No bin of sum `4` can hold a `3`, since the other items are `3`, `2` and zeros.
example : ¬UnitOpenShopChainsWeightedCompletionFeasible
    (packedWeights 1 4 [3, 3, 2, 0, 0, 0, 0, 0], packedArcs 1 4 [3, 3, 2, 0, 0, 0, 0, 0],
      2 * limit 1 (target 1 4)) := by
  rw [feasible_iff rfl rfl, schedulable_iff rfl rfl]
  unfold ExactFourBin
  decide +kernel

-- The items split into two parts of sum `5`, but not into two parts of four items each.
example : ¬UnitOpenShopChainsWeightedCompletionFeasible
    (packedWeights 1 5 [5, 1, 1, 1, 1, 1, 0, 0], packedArcs 1 5 [5, 1, 1, 1, 1, 1, 0, 0],
      2 * limit 1 (target 1 5)) := by
  rw [feasible_iff rfl rfl, schedulable_iff rfl rfl]
  unfold ExactFourBin
  decide +kernel

/-! ### Formulas -/

-- The empty formula is accepted; a contradiction, an empty clause and malformed strings are not.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    unitOpenShopChainsWeightedCompletionDec (f (encodeCNF [])) = true ∧
    unitOpenShopChainsWeightedCompletionDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    unitOpenShopChainsWeightedCompletionDec (f (encodeCNF [[]])) = false ∧
    unitOpenShopChainsWeightedCompletionDec (f [true]) = false ∧
    unitOpenShopChainsWeightedCompletionDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitOpenShopChainsWeightedCompletion
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    cases hv0 : v 0 <;> simp [hv0] at hv
  · rw [Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · exact satDec_of_decodeCNF_eq_none (by decide)
  · exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionHardness
