/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Reflection at a straight side in the complex plane -/

open scoped InnerProductSpace ComplexConjugate

namespace MathlibExt

/-- **Inward reflection at a straight side.** Near `p`, inside a ball of radius `r > 0`,
suppose `U` is the open half-plane `σ * ((w - p) / e).im > 0` for a nonzero direction `e`
and a sign `σ = ±1`. If `p - s • d ∈ U` for a nonzero velocity `d` and `0 < s < r / ‖d‖`,
then `d` is not parallel to `e`. Its orthogonal reflection `v` in the real line spanned by
`e` is `e / conj e * conj d`, has norm `‖d‖`, and satisfies `p + t • v ∈ U` throughout
`0 < t < r / ‖d‖`.

The complex formula and the inward interval are derived here. The incoming step bounds
already imply positive radius, and the sign merely fixes which side is inside: the proof
uses the strict signed inequality without needing to normalize its multiplier.

Source: [S. Tabachnikov, *Geometry and Billiards* (author's preprint, Chapter 1, opening
discussion, Figure 1.1, pp. 1–2)][tabachnikov2005geometryBilliards] (not read; unverified),
for the reflection convention. -/
public theorem reflection_inward_straight_side :
  (∀ (U : Set ℂ) (p e d : ℂ) (r σ : ℝ), e ≠ 0 → 0 < r → (σ = -1 ∨ σ = 1) →
    (∀ w, ‖w-p‖ < r → (w ∈ U ↔ 0 < σ*((w-p)/e).im)) → d ≠ 0 →
    (∃ s : ℝ, 0<s ∧ s < r/‖d‖ ∧ p - s • d ∈ U) →
    let v := (2 * ⟪d,e⟫_ℝ / ⟪e,e⟫_ℝ) • e - d
    (¬∃ a : ℝ, d = a • e) ∧ v = e/conj e * conj d ∧ ‖v‖ = ‖d‖ ∧
      ∀ t : ℝ, 0<t → t<r/‖d‖ → p+t • v ∈ U) := by
  rintro U p e d r σ he _hr _hσ side hd ⟨s, hs, hsr, hin⟩ v
  have hsign : 0 < σ * (-(d / e).im) := by
    have hball : ‖p - s • d - p‖ < r := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
      exact (lt_div_iff₀ (norm_pos_iff.mpr hd)).mp hsr
    have h := (side _ hball).mp hin
    rw [sub_sub_cancel_left, neg_div, smul_div_assoc, Complex.neg_im, Complex.smul_im,
      smul_eq_mul, ← mul_neg, mul_left_comm] at h
    exact pos_of_mul_pos_right h hs.le
  have proj : ⟪d,e⟫_ℝ / ⟪e,e⟫_ℝ = (d / e).re := by
    rw [real_inner_comm e d, Complex.inner e d, real_inner_self_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.div_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, mul_neg, sub_neg_eq_add, add_div]
  have coord : v / e = conj (d / e) := by
    unfold v
    rw [sub_div, Complex.real_smul, mul_div_cancel_right₀ _ he, mul_div_assoc, proj,
      ← Complex.add_conj, add_sub_cancel_left]
  have hv : v = e / conj e * conj d := by
    rw [(div_eq_iff he).mp coord, map_div₀, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  have hn : ‖v‖ = ‖d‖ := by
    rw [← div_left_inj₀ (norm_ne_zero_iff.mpr he), ← norm_div, ← norm_div, coord,
      Complex.norm_conj]
  refine ⟨?_, hv, hn, ?_⟩
  · rintro ⟨a, ha⟩
    rw [ha, smul_div_assoc, div_self he, Complex.smul_im] at hsign
    simp at hsign
  · intro t ht htr
    have hball : ‖p + t • v - p‖ < r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, hn]
      exact (lt_div_iff₀ (norm_pos_iff.mpr hd)).mp htr
    apply (side _ hball).mpr
    rw [add_sub_cancel_left, smul_div_assoc, Complex.smul_im, smul_eq_mul, coord,
      Complex.conj_im, mul_left_comm]
    exact mul_pos ht hsign

end MathlibExt
