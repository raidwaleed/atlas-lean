/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThreeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to SET PACKING with sets of size at most three

* A polynomial-time map that preserves the decision on every bit string exists by the theorem. It
  sends a satisfiable formula to a yes-instance, and an unsatisfiable formula and a bit string that
  encodes no formula to no-instances.
* The exact cover instance with `q = 0` and no triple goes to a yes-instance.
* For `q = 2`, three well-formed triples of which two are equal and the third is disjoint from them
  go to a yes-instance, and three well-formed triples of which any two overlap go to an instance
  without a packing of two sets.
* With `q = 1`, a second list with two entries, with a repeated entry or with an entry out of range
  gives a malformed instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = setPackingSetSizeAtMostThreeDec (f x)) ∧
    setPackingSetSizeAtMostThreeDec (f (encodeCNF [[(0, true)]])) = true ∧
    setPackingSetSizeAtMostThreeDec (f (encodeCNF [[]])) = false ∧
    setPackingSetSizeAtMostThreeDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_setPackingSetSizeAtMostThree
  refine ⟨f, hf, h, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨_, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

example : WellFormed (toPacking (0, [])) ∧ SetPacking.SetPackingFeasible (toPacking (0, [])) :=
  ⟨by unfold WellFormed SetPacking.WellFormed; decide, [[]], by decide, by decide, by decide,
    by decide⟩

example : WellFormed (toPacking (2, [[0, 1, 2], [0, 1, 2], [3, 4, 5]])) ∧
    SetPacking.SetPackingFeasible (toPacking (2, [[0, 1, 2], [0, 1, 2], [3, 4, 5]])) :=
  ⟨by unfold WellFormed SetPacking.WellFormed; decide, [[0, 1, 2], [3, 4, 5]], by decide,
    by decide, by decide, by simp⟩

example : ¬ SetPacking.SetPackingFeasible (toPacking (2, [[0, 1, 2], [2, 3, 4], [0, 4, 5]])) := by
  intro h
  have h' := ((toPacking_correct (2, [[0, 1, 2], [2, 3, 4], [0, 4, 5]])).2
    ⟨by unfold WellFormed SetPacking.WellFormed; decide, h⟩).2
  revert h'
  simp only [ExactCoverBy3Sets.ExactCoverBy3SetsFeasible, ← List.mem_sublists]
  decide

example : ¬ WellFormed (toPacking (1, [[0, 1, 2], [0, 1]])) ∧
    ¬ WellFormed (toPacking (1, [[0, 1, 2], [0, 1, 1]])) ∧
    ¬ WellFormed (toPacking (1, [[0, 1, 2], [0, 1, 3]])) := by
  unfold WellFormed SetPacking.WellFormed
  decide

end MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree
