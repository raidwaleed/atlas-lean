/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CircularOnesMatrixAugmentationSatDecPolyManyOneRedCircularOnesMatrixAugmentation
import CSLibExt.Complexity.NPComplete.CircularOnesMatrixAugmentationNPComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to CIRCULAR ONES MATRIX AUGMENTATION

A single polynomial-time many-one reduction from SAT has the following outcomes.

* The encoding of two unit clauses on one variable maps to a yes-instance exactly when the two
  clauses have the same polarity.
* The bit string `[true]`, which does not encode a formula, maps to a no-instance.

Three more examples compute the map from CONSECUTIVE ONES MATRIX AUGMENTATION.

* The `1 × 2` matrix with the row `1 0` and the bound `1` gets two columns of zeros and keeps the
  bound `1`.
* The same matrix with the bound `9` gets four columns of zeros and the bound `3`.
* The same matrix with the bound `0`, which is not well formed, maps to the bound `0`.

The last example states that the problem is NP-complete.
-/

namespace CSLibExtTest.Complexity.NPComplete.CircularOnesMatrixAugmentationReduction

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation

/-- One polynomial-time map preserves the decision on every bit string and has the outcomes listed
above. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = circularOnesMatrixAugmentationDec (f x)) ∧
    (∀ (n : ℕ) (a b : Bool),
      circularOnesMatrixAugmentationDec (f (encodeCNF [[(n, a)], [(n, b)]])) = true ↔ a = b) ∧
    circularOnesMatrixAugmentationDec (f [true]) = false := by
  obtain ⟨f, htime, hdec⟩ := satDec_polyManyOneRed_circularOnesMatrixAugmentation
  refine ⟨f, htime, hdec, fun n a b => ?_, ?_⟩
  · rw [← hdec, satDec_encodeCNF]
    constructor
    · rintro ⟨v, hv⟩
      have ha : v n = a := by simpa using hv [(n, a)] (by simp)
      have hb : v n = b := by simpa using hv [(n, b)] (by simp)
      exact ha.symm.trans hb
    · rintro rfl
      exact ⟨fun _ => a, by simp⟩
  · rw [← hdec]
    exact satDec_of_decodeCNF_eq_none rfl

/-- The bound `1`. -/
example : convert (2, [[true, false]], 1) = (4, [[true, false, false, false]], 1) := by decide

/-- The bound `9` becomes one more than the number of entries. -/
example : convert (2, [[true, false]], 9) =
    (6, [[true, false, false, false, false, false]], 3) := by decide

/-- The bound `0` stays `0`. -/
example : convert (2, [[true, false]], 0) = (3, [[true, false, false]], 0) := by decide

/-- CIRCULAR ONES MATRIX AUGMENTATION is NP-complete. -/
example : Cslib.Complexity.NPComplete circularOnesMatrixAugmentationDec :=
  circularOnesMatrixAugmentation_npComplete

end CSLibExtTest.Complexity.NPComplete.CircularOnesMatrixAugmentationReduction
