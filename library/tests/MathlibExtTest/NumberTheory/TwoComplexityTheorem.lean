/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoComplexityTheorem

/-!
# Tests for `MathlibExt.NumberTheory.TwoComplexityWanted.logb_le_complexityL_le`
-/

namespace MathlibExtTest.NumberTheory.TwoComplexityTheorem

open MathlibExt.NumberTheory.TwoComplexityWanted

/-- Positive nonzero test for `l = 3, n = 15`. -/
theorem logb_le_complexityL_le_three_fifteen :
    Real.logb 3 15 ≤ (complexityL 3 15 : ℝ) ∧
      (complexityL 3 15 : ℝ) ≤ 3 * Real.logb 3 15 - 1 :=
  logb_le_complexityL_le 3 15 (by decide) (by decide) (by decide)

/-- Positive nonzero test for `l = 4, n = 28`. -/
theorem logb_le_complexityL_le_four_twentyEight :
    Real.logb 4 28 ≤ (complexityL 4 28 : ℝ) ∧
      (complexityL 4 28 : ℝ) ≤ 4 * Real.logb 4 28 - 1 :=
  logb_le_complexityL_le 4 28 (by decide) (by decide) (by decide)

/-- Negative boundary test when `hln : l ∣ n` is dropped: for `l = 3` and `n = 5`, both
`1 < 3` and `1 ≤ 5` hold, but `3 ∤ 5`, so `complexityL 3 5 = 0 < Real.logb 3 5` and the lower
bound fails. -/
theorem logb_le_complexityL_fails_without_dvd :
    ¬ (Real.logb 3 5 ≤ (complexityL 3 5 : ℝ)) := by
  have hdvd : ∀ k m, CanBuild 3 k m → 3 ∣ m := by
    intro k m h
    induction h with
    | base => exact dvd_refl 3
    | add _ _ ih₁ ih₂ => exact dvd_add ih₁ ih₂
    | mul _ _ ih₁ _ => exact dvd_mul_of_dvd_left ih₁ _
  have hno : ¬ ∃ k, CanBuild 3 k 5 := by
    rintro ⟨k, hk⟩
    exact absurd (hdvd k 5 hk) (by decide)
  have hzero : complexityL 3 5 = 0 := by
    unfold complexityL
    simp [hno]
  rw [hzero, Nat.cast_zero, not_le]
  exact Real.logb_pos (by norm_num) (by norm_num)

end MathlibExtTest.NumberTheory.TwoComplexityTheorem
