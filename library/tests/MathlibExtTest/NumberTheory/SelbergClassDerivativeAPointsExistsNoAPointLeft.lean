/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsExistsNoAPointLeft

/-! # Tests for the exclusion of far-left a-points -/

namespace MathlibExtTest.NumberTheory.SelbergClassDerivativeAPointsExistsNoAPointLeft

open MetaMathlibExt

-- The first derivative avoids both nonzero targets on a common far-left region.
example (F : SelbergClassFunction) :
    ∃ E T : ℝ, E ≤ 0 ∧ ∀ s : ℂ, s.re ≤ E → T ≤ |s.im| →
      deriv F.toFun s ∉ ({1, -1} : Set ℂ) := by
  obtain ⟨E₁, hE₁, T₁, h₁⟩ := F.exists_no_aPoint_left 1 le_rfl 1 (Or.inl one_ne_zero)
  obtain ⟨E₂, _, T₂, h₂⟩ := F.exists_no_aPoint_left 1 le_rfl (-1)
    (Or.inl (neg_ne_zero.mpr one_ne_zero))
  refine ⟨min E₁ E₂, max T₁ T₂, (min_le_left ..).trans hE₁, fun s hs ht ↦ ?_⟩
  have h₁' : deriv F.toFun s ≠ 1 := by
    simpa only [iteratedDeriv_one] using
      h₁ s (hs.trans (min_le_left ..)) ((le_max_left ..).trans ht)
  have h₂' : deriv F.toFun s ≠ -1 := by
    simpa only [iteratedDeriv_one] using
      h₂ s (hs.trans (min_le_right ..)) ((le_max_right ..).trans ht)
  simp [h₁', h₂']

-- A nonzero coefficient permits the target zero, giving a nonvanishing second derivative.
example (F : SelbergClassFunction) (h₂ : F.coeff 2 ≠ 0) :
    ∃ E T : ℝ, E ≤ 0 ∧ ∀ t : ℝ, T ≤ |t| →
      0 < ‖iteratedDeriv 2 F.toFun ((E : ℂ) + (t : ℂ) * Complex.I)‖ := by
  obtain ⟨E, hE, T, h⟩ := F.exists_no_aPoint_left 2 (by norm_num) 0 (Or.inr ⟨2, le_rfl, h₂⟩)
  refine ⟨E, T, hE, fun t ht ↦ norm_pos_iff.mpr ?_⟩
  exact h _ (by simp [Complex.mul_re]) (by simpa [Complex.mul_im] using ht)

end MathlibExtTest.NumberTheory.SelbergClassDerivativeAPointsExistsNoAPointLeft
