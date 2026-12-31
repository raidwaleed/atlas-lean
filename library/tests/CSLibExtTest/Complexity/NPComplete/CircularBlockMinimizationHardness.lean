/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CircularBlockMinimizationHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the polynomial-time many-one reduction from SAT to CIRCULAR BLOCK MINIMIZATION

* By the theorem there is a polynomial-time many-one map `f` from SAT that preserves the answer on
  every bit string. Its images of a satisfiable formula, of an unsatisfiable formula and of a bit
  string that encodes no formula are respectively yes-, no- and no-instances.
* The matrix with the rows `110`, `011` and `101` and the bound `3` is a no-instance of the linear
  problem and a yes-instance of the circular one; with the added zero column it is a no-instance of
  the circular problem.
* A matrix with a row of the wrong length stays malformed when the zero column is added.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary ConsecutiveBlockMinimization

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = circularBlockMinimizationDec (f x)) ∧
    circularBlockMinimizationDec (f (encodeCNF [[(0, true)]])) = true ∧
    circularBlockMinimizationDec (f (encodeCNF [[]])) = false ∧
    circularBlockMinimizationDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_circularBlockMinimization
  refine ⟨f, hf, h, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨_, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

/-- The rows `110`, `011` and `101` with the bound `3`. -/
private def cycle : ConsecutiveBlockMinimizationInstance :=
  (3, [[true, true, false], [false, true, true], [true, false, true]], 3)

private theorem not_consecutive_cycle : ¬ ConsecutiveBlockMinimizationFeasible cycle := by
  unfold ConsecutiveBlockMinimizationFeasible
  decide +revert

example : ¬ ConsecutiveBlockMinimizationFeasible cycle ∧
    CircularBlockMinimizationFeasible cycle ∧
    ¬ CircularBlockMinimizationFeasible (addZeroColumn cycle) :=
  ⟨not_consecutive_cycle, ⟨Equiv.refl _, by decide⟩, fun h =>
    not_consecutive_cycle (consecutive_of_feasible (by decide) h)⟩

example : ¬ WellFormed (addZeroColumn (2, [[true]], 1)) := by
  unfold WellFormed
  decide

end MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization
