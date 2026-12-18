/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.MetricWuPlanesTheorems
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum

namespace MetricWuPlanesTheoremsTest

open WuPlane

/-- Positive test for `WuStructure.IsMetricWuPlane.isSymmetricPoint_unique` on `realPlane`
with nonzero points `(1, 0)` and `(3, 0)`. -/
example {C₁ C₂ : ℝ × ℝ}
    (h1 : realPlane.IsSymmetricPoint (1, 0) (3, 0) C₁)
    (h2 : realPlane.IsSymmetricPoint (1, 0) (3, 0) C₂) :
    C₁ = C₂ :=
  realPlane_isOrderedOrigamiPlane.toIsMetricWuPlane.isSymmetricPoint_unique h1 h2

/-- Concrete uniqueness witness for `isSymmetricPoint_unique` on `realPlane`:
any point symmetric to `(1, 0)` across `(3, 0)` equals `(5, 0)`. -/
example {C : ℝ × ℝ} (hC : realPlane.IsSymmetricPoint (1, 0) (3, 0) C) :
    C = (5, 0) := by
  have h5 : realPlane.IsSymmetricPoint (1, 0) (3, 0) (5, 0) := by
    change (coordinatePlane ℝ).IsSymmetricPoint (1, 0) (3, 0) (5, 0)
    rw [coordinatePlane_isSymmetricPoint_iff]
    ext <;> norm_num [smul_eq_mul]
  exact realPlane_isOrderedOrigamiPlane.toIsMetricWuPlane.isSymmetricPoint_unique hC h5

/-- Positive test for `WuStructure.IsMetricWuPlane.isMidpoint_unique` on `realPlane`:
any midpoint of `(1, 2)` and `(5, 4)` equals `(3, 3)`. -/
example {M : ℝ × ℝ} (hM : realPlane.IsMidpoint (1, 2) (5, 4) M) :
    M = (3, 3) := by
  have h3 : realPlane.IsMidpoint (1, 2) (5, 4) (3, 3) := by
    change (coordinatePlane ℝ).IsMidpoint (1, 2) (5, 4) (3, 3)
    rw [coordinatePlane_isMidpoint_iff (by norm_num : (2 : ℝ) ≠ 0)]
    ext <;> norm_num [smul_eq_mul]
  exact realPlane_isOrderedOrigamiPlane.toIsMetricWuPlane.isMidpoint_unique hM h3

/-- Positive test for `WuStructure.IsMetricWuPlane.exists_isSymmetricLine` on `realPlane`
reflecting `y = 0` across `x - y = 0`. -/
example :
    ∃ ℓ₂ : CoordinateLine ℝ,
      realPlane.IsSymmetricLine
        (CoordinateLine.ofEquation 0 1 0 (Or.inr one_ne_zero))
        (CoordinateLine.ofEquation 1 (-1) 0 (Or.inl one_ne_zero)) ℓ₂ := by
  have hnot : ¬ realPlane.IsIsotropic
      (CoordinateLine.ofEquation (1 : ℝ) (-1) 0 (Or.inl one_ne_zero)) := by
    rintro ⟨a₀, b₀, c₀, a₁, b₁, c₁, h0, h1, hdot⟩
    have hp1 : (1, 1) ∈ (CoordinateLine.ofEquation (1 : ℝ) (-1) 0 (Or.inl one_ne_zero)).1 := by
      change (1 : ℝ) * 1 + (-1) * 1 + 0 = 0; norm_num
    have hp0 : (0, 0) ∈ (CoordinateLine.ofEquation (1 : ℝ) (-1) 0 (Or.inl one_ne_zero)).1 := by
      change (1 : ℝ) * 0 + (-1) * 0 + 0 = 0; norm_num
    have hp10 : (1, 0) ∉ (CoordinateLine.ofEquation (1 : ℝ) (-1) 0 (Or.inl one_ne_zero)).1 := by
      change ¬ ((1 : ℝ) * 1 + (-1) * 0 + 0 = 0); norm_num
    have h1_0 : a₀ * 1 + b₀ * 1 + c₀ = 0 := by rw [h0] at hp1; exact hp1
    have h0_0 : a₀ * 0 + b₀ * 0 + c₀ = 0 := by rw [h0] at hp0; exact hp0
    have h1_1 : a₁ * 1 + b₁ * 1 + c₁ = 0 := by rw [h1] at hp1; exact hp1
    have h0_1 : a₁ * 0 + b₁ * 0 + c₁ = 0 := by rw [h1] at hp0; exact hp0
    have hne0 : a₀ ≠ 0 := by
      intro ha0; apply hp10; rw [h0]; change a₀ * 1 + b₀ * 0 + c₀ = 0; linarith
    have hne1 : a₁ ≠ 0 := by
      intro ha1; apply hp10; rw [h1]; change a₁ * 1 + b₁ * 0 + c₁ = 0; linarith
    have hb0 : b₀ = -a₀ := by linarith
    have hb1 : b₁ = -a₁ := by linarith
    rw [hb0, hb1] at hdot
    have hmul : a₀ * a₁ = 0 := by linarith
    rcases mul_eq_zero.mp hmul with ha0 | ha1
    · exact hne0 ha0
    · exact hne1 ha1
  exact realPlane_isOrderedOrigamiPlane.toIsMetricWuPlane.exists_isSymmetricLine hnot _

/-- Positive test for `realPlane_isOrderedOrigamiPlane`: `(H*6)` produces a fold placing
`(1, 0)` onto `x = 0` and `(0, 1)` onto `y = 0`. -/
example :
    ∃ m : CoordinateLine ℝ,
      realPlane.IsFoldOnto m (1, 0) (CoordinateLine.ofEquation 1 0 0 (Or.inl one_ne_zero)) ∧
      realPlane.IsFoldOnto m (0, 1) (CoordinateLine.ofEquation 0 1 0 (Or.inr one_ne_zero)) := by
  refine realPlane_isOrderedOrigamiPlane.axiomH6 (1, 0) (0, 1)
    (CoordinateLine.ofEquation 1 0 0 (Or.inl one_ne_zero))
    (CoordinateLine.ofEquation 0 1 0 (Or.inr one_ne_zero))
    (by change ¬ (1 * 1 + 0 * 0 + 0 = 0); norm_num)
    (by change ¬ (0 * 0 + 1 * 1 + 0 = 0); norm_num)
    (by
      rintro (heq | hdisj)
      · have hmem : ((0 : ℝ), (1 : ℝ)) ∈
            (CoordinateLine.ofEquation (1 : ℝ) 0 0 (Or.inl one_ne_zero)).1 := by
          change (1 : ℝ) * 0 + 0 * 1 + 0 = 0; norm_num
        rw [heq] at hmem
        change (0 : ℝ) * 0 + 1 * 1 + 0 = 0 at hmem
        norm_num at hmem
      · exact hdisj ⟨(0, 0), by change 1 * 0 + 0 * 0 + 0 = 0; norm_num,
          by change 0 * 0 + 1 * 0 + 0 = 0; norm_num⟩)
    (Or.inl (by intro h; have := congrArg Prod.fst h; norm_num at this))

/-- Negative boundary test for `exists_isSymmetricLine`: in `coordinatePlane ℂ`, the isotropic
line `x + i y = 0` is isotropic, so no line can be symmetric across it. -/
example :
    ¬ ∃ ℓ₂ : CoordinateLine ℂ,
      (coordinatePlane ℂ).IsSymmetricLine
        (CoordinateLine.ofEquation 1 Complex.I 0 (Or.inl one_ne_zero))
        (CoordinateLine.ofEquation 1 Complex.I 0 (Or.inl one_ne_zero)) ℓ₂ := by
  rintro ⟨ℓ₂, hnot, _⟩
  apply hnot
  refine ⟨1, Complex.I, 0, 1, Complex.I, 0, rfl, rfl, ?_⟩
  simp

/-- Negative boundary test for `realPlane_isOrderedOrigamiPlane`: `(2, 0)` does not lie
strictly between `(0, 0)` and `(1, 0)`. -/
example : ¬ realPlane.Be (0, 0) (2, 0) (1, 0) := by
  intro hbe
  have h := realPlane_isOrderedOrigamiPlane.be_trichotomy (0, 0) (2, 0) (1, 0)
    (by intro h0; have := congrArg Prod.fst h0; norm_num at this)
    (by intro h0; have := congrArg Prod.fst h0; norm_num at this)
    (by intro h0; have := congrArg Prod.fst h0; norm_num at this)
    ⟨CoordinateLine.ofEquation 0 1 0 (Or.inr one_ne_zero),
      by change 0 * 0 + 1 * 0 + 0 = 0; norm_num,
      by change 0 * 2 + 1 * 0 + 0 = 0; norm_num,
      by change 0 * 1 + 1 * 0 + 0 = 0; norm_num⟩
  have h12 : realPlane.Be (0, 0) (1, 0) (2, 0) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Wbtw, affineSegment_eq_segment, segment_eq_image_lineMap ℝ (0, 0) (2, 0)]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
        ext <;> simp [AffineMap.lineMap_apply_module]⟩
    · intro h0; have := congrArg Prod.fst h0; norm_num at this
    · intro h0; have := congrArg Prod.fst h0; norm_num at this
  exact h.2.2.1 ⟨hbe, h12⟩

end MetricWuPlanesTheoremsTest
