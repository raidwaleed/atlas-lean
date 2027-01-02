/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.Polynomial.NormalizedFirstLetter

/-! # Tests of the first three normalized first-letter rows -/

open MathlibExt MathlibExt.firstLetter Polynomial Finset

namespace NormalizedFirstLetterTest

variable (q : ℝ)

/-- The base row and the two different slots of row two. -/
example : firstLetter q 1 1 = 1 ∧ firstLetter q 2 1 = X + C q ∧ firstLetter q 2 2 = X := by
  rw [first q (n := 1) le_rfl, last q (n := 1) le_rfl]
  simp

/-- The extra shift multiplies only the first entry, not the entire row sum. -/
example : firstLetter q 3 1 = (X + C q) ^ 2 + X := by
  rw [first q (n := 2) (by decide), Icc_self, sum_singleton,
    first q (n := 1) le_rfl, last q (n := 1) le_rfl]
  simp [pow_two]

/-- The second slot still includes the last entry of row two in the suffix. -/
example : firstLetter q 3 2 = X * (X + C q) + X := by
  rw [later q (n := 2) le_rfl (by decide), Nat.Ico_succ_singleton 1, Icc_self,
    sum_singleton, sum_singleton, first q (n := 1) le_rfl, last q (n := 1) le_rfl]
  simp

/-- At the last slot the empty suffix contributes nothing. -/
example : firstLetter q 3 3 = X * (2 * X + C q) := by
  rw [later q (n := 2) (by decide) le_rfl, Icc_eq_empty_of_lt (by decide), sum_empty,
    sum_Ico_succ_top (b := 2) (by decide), Nat.Ico_succ_singleton 1, sum_singleton,
    first q (n := 1) le_rfl, last q (n := 1) le_rfl]
  simp
  ring

/-- The exceptional first difference of row two is the constant `-q`. -/
example : firstLetter q 2 2 - firstLetter q 2 1 = -C q := by
  rw [second_sub_first q (n := 1) le_rfl, initial, mul_one]

/-- The last ordinary difference at shift one uses `X - 1`, not the special correction. -/
example : firstLetter 1 3 3 - firstLetter 1 3 2 = (X - 1) * X := by
  rw [adjacent 1 (i := 2) (n := 2) le_rfl le_rfl, last 1 (n := 1) le_rfl]
  simp

/-- The upper endpoint of the shift interval and the last position are included. -/
example (n : ℕ) : (firstLetter 1 (n + 1) (n + 1)).natDegree = n :=
  (row_properties (q := 1) ⟨zero_lt_one, le_rfl⟩ (Nat.succ_pos n) le_rfl).2.2.2

end NormalizedFirstLetterTest
