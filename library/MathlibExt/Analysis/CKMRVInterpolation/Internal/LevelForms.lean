/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.Holomorphic
public import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.LevelTwoForms
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.NumberTheory.ModularForms.Bounds
import MathlibExt.Analysis.CKMRVInterpolation.Internal.GrowthRecursion
import MathlibExt.NumberTheory.ModularForms.CuspTiles

/-!
# Growth of `E₂`, of modular forms of level one and of `formV` and `formW`

The Eisenstein series `E₂`, the modular forms of level one and the functions `formV` and `formW` of
`CohnElkiesMagicFunctionDimTwentyFour.Internal.LevelTwoForms` have moderate growth. There are two
holomorphic functions of moderate growth with simple values at `z + 1` and `-1/z`
(`exists_primitives`); they are constructed as primitives of `formV` and `formW`.
-/

open UpperHalfPlane ModularGroup Filter Topology
open EisensteinSeries (E2)
open MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
open scoped Real Manifold MatrixGroups ModularForm Modular

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

public section

/-! ### Growth -/

private lemma bdd_on_fd {f : ℍ → ℂ} (hf : Continuous f) (hb : IsBoundedAtImInfty f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ 𝒟, ‖f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_fundamental_domain_of_isBigO hf (t := 0)
    (by simpa only [Real.rpow_zero] using! hb)
  refine ⟨|C|, abs_nonneg C, fun z hz ↦ ?_⟩
  have := hC z hz
  rw [Real.rpow_zero, mul_one] at this
  exact this.trans (le_abs_self C)

-- A pair of functions is moderate if it is bounded by a power of the size on the fundamental domain
-- and if, in the way stated, its values at `z` are controlled by those at `-1/z` and its values at
-- `z + n` by those at `z`.
private lemma umod_pair {f g : ℍ → ℂ} {κ b m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ z, ‖f z‖ + ‖g z‖ ≤ ‖(z : ℂ)‖⁻¹ ^ κ * (‖f (S • z)‖ + ‖g (S • z)‖ + C * size z ^ m))
    (hT : ∀ z, ∀ n : ℤ, ‖f (T ^ n • z)‖ + ‖g (T ^ n • z)‖ ≤
      C * (1 + |(n : ℝ)|) ^ b * (‖f z‖ + ‖g z‖ + size z ^ m))
    (hD : ∀ z ∈ 𝒟, ‖f z‖ + ‖g z‖ ≤ C * size z ^ m) :
    UMod (fun _ : Unit ↦ f) ∧ UMod (fun _ : Unit ↦ g) := by
  obtain ⟨C', m', h⟩ := growth_of_steps (Ω := Set.univ) (N := fun (_ : Unit) z ↦ ‖f z‖ + ‖g z‖)
    (fun _ _ _ ↦ Set.mem_univ _) hC (fun _ _ ↦ by positivity) (fun _ z _ ↦ hS z)
    (fun _ z _ n ↦ hT z n) (fun _ z _ hz ↦ hD z hz)
  exact ⟨⟨C', m', fun i z ↦ by have := h i z (Set.mem_univ z); linarith [norm_nonneg (g z)]⟩,
    ⟨C', m', fun i z ↦ by have := h i z (Set.mem_univ z); linarith [norm_nonneg (f z)]⟩⟩

-- The Eisenstein series `E₂` has moderate growth.
lemma umod_E2 : UMod fun _ : Unit ↦ E2 := by
  obtain ⟨C, hC, h⟩ := bdd_on_fd (Hol.iff_mdifferentiable.mpr E2_mdifferentiable).continuous
    EisensteinSeries.isBoundedAtImInfty_E2
  set c : ℂ := 6 * Complex.I / π
  refine (umod_pair (f := E2) (g := fun _ ↦ 0) (κ := 2) (b := 0) (m := 1)
    (C := C + ‖c‖ + 1) (by positivity) (fun z ↦ ?_) (fun z n ↦ ?_) (fun z hz ↦ ?_)).1
  · simp only [norm_zero, add_zero]
    have hz : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_zero z)
    have h1 : E2 (S • z) = (z : ℂ) ^ 2 * E2 z - c * z :=
      E2_neg_inv (by rw [coe_S_smul, neg_div, one_div])
    have h2 : E2 z = ((z : ℂ) ^ 2)⁻¹ * (E2 (S • z) + c * z) := by
      rw [h1, sub_add_cancel, inv_mul_cancel_left₀ hz]
    rw [h2, norm_mul, norm_inv, norm_pow, ← inv_pow]
    gcongr
    refine (norm_add_le _ _).trans ?_
    gcongr
    rw [norm_mul, pow_one]
    have h3 := norm_le_size z
    have h4 := size_nonneg z
    calc ‖c‖ * ‖(z : ℂ)‖ ≤ ‖c‖ * size z := by gcongr
      _ ≤ _ := by gcongr; linarith
  · simp only [norm_zero, add_zero, pow_zero, mul_one, pow_one]
    rw [T_zpow_smul_of_periodic EisensteinSeries.E2_T_smul]
    have h3 := norm_nonneg (E2 z)
    have h4 := size_nonneg z
    have h5 := norm_nonneg c
    nlinarith
  · simp only [norm_zero, add_zero, pow_one]
    have h3 := h z hz
    have h4 := one_le_size z
    have h5 := norm_nonneg c
    nlinarith

-- A modular form of level one has moderate growth.
lemma umod_modularForm {j : ℕ} (f : ModularForm 𝒮ℒ (j : ℤ)) :
    UMod fun _ : Unit ↦ (f : ℍ → ℂ) := by
  obtain ⟨C, h⟩ := ModularFormClass.exists_bound (Int.natCast_nonneg j) f
  refine ⟨|C|, j, fun _ z ↦ (h z).trans ?_⟩
  have h1 : max 1 (1 / z.im ^ (j : ℤ)) ≤ size z ^ j := by
    rw [zpow_natCast, one_div, ← inv_pow]
    exact max_le (one_le_size_pow z j)
      (pow_le_pow_left₀ (inv_nonneg.mpr z.im_pos.le) (inv_im_le_size z) j)
  exact mul_le_mul (le_abs_self C) h1 (by positivity) (abs_nonneg C)

private lemma umod_E2_comp {φ : ℍ → ℍ} (h : ∀ z, size (φ z) ≤ 3 * size z) :
    UMod fun _ : Unit ↦ fun z ↦ E2 (φ z) := by
  obtain ⟨C, hC, m, hb⟩ := umod_E2.exists_nonneg
  refine ⟨C * 3 ^ m, m, fun _ z ↦ (hb () _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact size_nonneg _
  · exact h z

-- The functions `formV` and `formW` have moderate growth.
lemma umod_form : UMod (fun _ : Unit ↦ formV) ∧ UMod (fun _ : Unit ↦ formW) := by
  have h1 : UMod fun _ : Unit ↦ fun z ↦ E2 (halve z) := umod_E2_comp fun z ↦ by
    have hi : (halve z).im = z.im / 2 := by change ((z : ℂ) / 2).im = _; simp
    have hr : (halve z).re = z.re / 2 := by change ((z : ℂ) / 2).re = _; simp
    have hy := z.im_pos
    rw [size_eq, size_eq, normSq_eq, normSq_eq, hi, hr, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hy]
    nlinarith [mul_nonneg hy.le (sq_nonneg z.re), mul_nonneg hy.le (sq_nonneg z.im)]
  have h2 : UMod fun _ : Unit ↦ fun z ↦ E2 (halveShift z) := umod_E2_comp fun z ↦ by
    have hi : (halveShift z).im = z.im / 2 := by change (((z : ℂ) + 1) / 2).im = _; simp
    have hr : (halveShift z).re = (z.re + 1) / 2 := by change (((z : ℂ) + 1) / 2).re = _; simp
    have hy := z.im_pos
    rw [size_eq, size_eq, normSq_eq, normSq_eq, hi, hr, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hy]
    nlinarith [mul_nonneg hy.le (sq_nonneg (z.re - 1)), mul_nonneg hy.le (sq_nonneg z.im)]
  have h3 : UMod fun _ : Unit ↦ fun z ↦ E2 (double z) := umod_E2_comp fun z ↦ by
    have hi : (double z).im = 2 * z.im := by change (2 * (z : ℂ)).im = _; simp
    have hr : (double z).re = 2 * z.re := by change (2 * (z : ℂ)).re = _; simp
    have hy := z.im_pos
    rw [size_eq, size_eq, normSq_eq, normSq_eq, hi, hr, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hy]
    nlinarith [mul_nonneg hy.le (sq_nonneg z.re), mul_nonneg hy.le (sq_nonneg z.im)]
  have hV : formV = fun z ↦ 1 / 3 * (E2 (halveShift z) - E2 (halve z)) := by
    funext z; rw [formV]; ring
  have hW : formW = fun z ↦ 1 / 3 * (4 * E2 (double z) - E2 (halveShift z)) := by
    funext z; rw [formW]; ring
  rw [hV, hW]
  exact ⟨(h2.sub h1).const_mul _, ((h3.const_mul 4).sub h2).const_mul _⟩

private lemma tendsto_of_im {φ : ℍ → ℍ} {c : ℝ} (hc : 0 < c) (h : ∀ z, (φ z).im = c * z.im) :
    Tendsto φ atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  exact (tendsto_comap.const_mul_atTop hc).congr fun z ↦ (h z).symm

private lemma tendsto_formW : Tendsto formW atImInfty (𝓝 1) := by
  have h1 := EisensteinSeries.tendsto_E2_atImInfty
  have h2 : Tendsto double atImInfty atImInfty := tendsto_of_im two_pos fun z ↦ by
    change (2 * (z : ℂ)).im = _; simp
  have h3 : Tendsto halveShift atImInfty atImInfty := tendsto_of_im one_half_pos fun z ↦ by
    change (((z : ℂ) + 1) / 2).im = _; simp; ring
  have h := (((h1.comp h2).const_mul 4).sub (h1.comp h3)).div_const 3
  norm_num at h
  exact h

/-! ### Primitives of `formV` and `formW` -/

-- The function `P` on the upper half-plane is a primitive of `f`.
private def HasD (P f : ℍ → ℂ) : Prop := ∀ z : ℍ, HasDerivAt (P ∘ ofComplex) (f z) (z : ℂ)

private lemma HasD.hol {P f : ℍ → ℂ} (h : HasD P f) : Hol P := fun w hw ↦ by
  have := h ⟨w, hw⟩
  exact this.differentiableAt.differentiableWithinAt

private lemma exists_hasD {f : ℍ → ℂ} (hf : Hol f) : ∃ P, HasD P f := by
  obtain ⟨P, hP⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hf
  refine ⟨fun z ↦ P z, fun z ↦ ?_⟩
  have h1 := (hP z z.im_pos).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  rw [comp_ofComplex] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]

private lemma HasD.add {P Q f g : ℍ → ℂ} (h : HasD P f) (h' : HasD Q g) :
    HasD (fun z ↦ P z + Q z) fun z ↦ f z + g z := fun z ↦ (h z).add (h' z)

private lemma HasD.sub_const {P f : ℍ → ℂ} (h : HasD P f) (c : ℂ) : HasD (fun z ↦ P z - c) f :=
  fun z ↦ (h z).sub_const c

private lemma HasD.const {P : ℍ → ℂ} (h : HasD P fun _ ↦ 0) : ∃ c, ∀ z, P z = c := by
  have hU : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨c, hc⟩ := isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero hU h.hol
    fun w hw ↦ (h ⟨w, hw⟩).deriv
  exact ⟨c, fun z ↦ by rw [← hc z z.im_pos, comp_ofComplex]⟩

private lemma HasD.comp_T {P f : ℍ → ℂ} (h : HasD P f) :
    HasD (fun z ↦ P (T • z)) fun z ↦ f (T • z) := by
  intro z
  have h1 : HasDerivAt (fun w : ℂ ↦ w + 1) 1 (z : ℂ) := (hasDerivAt_id _).add_const 1
  have h2 := h (T • z)
  rw [coe_T_smul] at h2
  have h3 := h2.comp (z : ℂ) h1
  rw [mul_one] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  have h4 : 0 < (w + 1).im := by simpa using hw
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw,
    ofComplex_apply_of_im_pos h4]
  congr 1
  ext; rw [coe_T_smul]

private lemma HasD.comp_S {P f : ℍ → ℂ} (h : HasD P f) :
    HasD (fun z ↦ P (S • z)) fun z ↦ ((z : ℂ) ^ 2)⁻¹ * f (S • z) := by
  intro z
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have h1 : HasDerivAt (fun w : ℂ ↦ -w⁻¹) (((z : ℂ) ^ 2)⁻¹) (z : ℂ) := by
    have := (hasDerivAt_inv hz).neg
    rwa [neg_neg] at this
  have h2 := h (S • z)
  rw [coe_S_smul] at h2
  have h3 := h2.comp (z : ℂ) h1
  rw [mul_comm] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  have h4 : 0 < (-w⁻¹).im := by
    have := (S • (⟨w, hw⟩ : ℍ)).im_pos
    have h5 : ((S • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) = -w⁻¹ := coe_S_smul _
    rw [← h5]; exact this
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw,
    ofComplex_apply_of_im_pos h4]
  congr 1
  ext; rw [coe_S_smul]

-- A primitive of a function of moderate growth is bounded by a power of the size on the fundamental
-- domain.
private lemma HasD.bound_fd {P f : ℍ → ℂ} (h : HasD P f) (hf : UMod fun _ : Unit ↦ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ z ∈ 𝒟, ‖P z‖ ≤ C * size z ^ m := by
  obtain ⟨C, hC, m, hb⟩ := hf.exists_nonneg
  refine ⟨‖P UpperHalfPlane.I‖ + C * 4 ^ m * 2, by positivity, m + 1, fun z hz ↦ ?_⟩
  have hz1 : |z.re| ≤ 1 / 2 := hz.2
  have hz2 : 1 / 2 ≤ z.im := by
    have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
    nlinarith [z.im_pos]
  have hsz := two_le_size z
  -- points of the segment from `i` to `z`
  have hseg : ∀ w ∈ segment ℝ (Complex.I : ℂ) z, ∃ hw : 0 < w.im, size ⟨w, hw⟩ ≤ 4 * size z := by
    rintro w ⟨a, b, ha, hb', hab, rfl⟩
    have h1 : (a • Complex.I + b • (z : ℂ)).im = a + b * z.im := by simp
    have h2 : (a • Complex.I + b • (z : ℂ)).re = b * z.re := by simp
    have h3 : 1 / 2 ≤ a + b * z.im := by nlinarith
    have hw : 0 < (a • Complex.I + b • (z : ℂ)).im := by rw [h1]; linarith
    refine ⟨hw, ?_⟩
    set w' : ℍ := ⟨a • Complex.I + b • (z : ℂ), hw⟩ with hw'
    have h4 : w'.im = a + b * z.im := h1
    have h5 : w'.re = b * z.re := h2
    have hb1 : b ≤ 1 := by linarith
    have h6 : |w'.re| ≤ 1 / 2 := by
      rw [h5, abs_mul, abs_of_nonneg hb']
      calc b * |z.re| ≤ 1 * (1 / 2) := by gcongr
        _ = _ := one_mul _
    refine (size_le_of_re h6).trans ?_
    rw [h4]
    have h7 : (a + b * z.im)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have h8 : a + b * z.im ≤ 1 + size z := by
      have := im_le_size z
      nlinarith [z.im_pos]
    linarith
  have h1 : ‖(P ∘ ofComplex) z - (P ∘ ofComplex) Complex.I‖ ≤
      (C * (4 * size z) ^ m) * ‖(z : ℂ) - Complex.I‖ := by
    refine (convex_segment (Complex.I : ℂ) (z : ℂ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun w ↦ f (ofComplex w)) (fun w hw ↦ ?_) (fun w hw ↦ ?_) (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _)
    · obtain ⟨h2, -⟩ := hseg w hw
      rw [ofComplex_apply_of_im_pos h2]
      exact (h ⟨w, h2⟩).hasDerivWithinAt
    · obtain ⟨h2, h3⟩ := hseg w hw
      rw [ofComplex_apply_of_im_pos h2]
      refine (hb () _).trans ?_
      gcongr
      exact size_nonneg _
  rw [comp_ofComplex, show (P ∘ ofComplex) Complex.I = P UpperHalfPlane.I from
    comp_ofComplex P UpperHalfPlane.I] at h1
  have h2 : ‖(z : ℂ) - Complex.I‖ ≤ 2 * size z := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_I]
    linarith [norm_le_size z]
  have h3 : ‖P z‖ ≤ ‖P UpperHalfPlane.I‖ + ‖P z - P UpperHalfPlane.I‖ := by
    have : P z = P UpperHalfPlane.I + (P z - P UpperHalfPlane.I) := by ring
    conv_lhs => rw [this]
    exact norm_add_le _ _
  have h4 : 1 ≤ size z ^ (m + 1) := one_le_size_pow z _
  have hs0 := size_nonneg z
  calc ‖P z‖ ≤ ‖P UpperHalfPlane.I‖ + (C * (4 * size z) ^ m) * (2 * size z) := by
        refine h3.trans (add_le_add_right (h1.trans ?_) _)
        gcongr
    _ = ‖P UpperHalfPlane.I‖ * 1 + C * 4 ^ m * 2 * size z ^ (m + 1) := by
        rw [mul_pow, pow_succ]; ring
    _ ≤ ‖P UpperHalfPlane.I‖ * size z ^ (m + 1) + C * 4 ^ m * 2 * size z ^ (m + 1) := by gcongr
    _ = _ := by ring

-- There are holomorphic functions `A` and `B` of moderate growth and a constant `c ≠ 0` with the
-- stated values at `z + 1` and `-1/z`. The functions constructed in the proof are primitives of
-- `formV` and `formW`, which the statement does not record.
theorem exists_primitives : ∃ (A B : ℍ → ℂ) (c : ℂ), c ≠ 0 ∧ Hol A ∧ Hol B ∧
    UMod (fun _ : Unit ↦ A) ∧ UMod (fun _ : Unit ↦ B) ∧ (∀ z, A (T • z) = -A z) ∧
    (∀ z, B (T • z) = A z + B z + c) ∧ (∀ z, A (S • z) = -B z) ∧ ∀ z, B (S • z) = -A z := by
  obtain ⟨P₁, h₁⟩ := exists_hasD (Hol.iff_mdifferentiable.mpr mdifferentiable_formV)
  obtain ⟨P₂, h₂⟩ := exists_hasD (Hol.iff_mdifferentiable.mpr mdifferentiable_formW)
  obtain ⟨c₁, hc₁⟩ : ∃ c, ∀ z, P₁ (T • z) + P₁ z = c := by
    have h3 := h₁.comp_T.add h₁
    simp only [fun z : ℍ ↦ formV_add_one (coe_T_smul z), neg_add_cancel] at h3
    exact h3.const
  set A : ℍ → ℂ := fun z ↦ P₁ z - c₁ / 2 with hA
  have hAD : HasD A formV := h₁.sub_const _
  have hAT : ∀ z, A (T • z) = -A z := fun z ↦ by
    simp only [hA]; linear_combination hc₁ z
  obtain ⟨c₂, hc₂⟩ : ∃ c, ∀ z, A (S • z) + P₂ z = c := by
    have h3 := hAD.comp_S.add h₂
    have h4 : (fun z : ℍ ↦ ((z : ℂ) ^ 2)⁻¹ * formV (S • z) + formW z) = fun _ ↦ 0 := by
      funext z
      have hz : (z : ℂ) ≠ 0 := ne_zero z
      rw [formV_neg_inv (τ := z) (by rw [coe_S_smul, neg_div, one_div])]
      field_simp
      ring
    rw [h4] at h3
    exact h3.const
  set B : ℍ → ℂ := fun z ↦ P₂ z - c₂ with hB
  have hBD : HasD B formW := h₂.sub_const _
  have hAS : ∀ z, A (S • z) = -B z := fun z ↦ by
    simp only [hB]; linear_combination hc₂ z
  have hBS : ∀ z, B (S • z) = -A z := fun z ↦ by
    have := hAS (S • z)
    rw [S_smul_S_smul] at this
    rw [this, neg_neg]
  obtain ⟨c, hc⟩ : ∃ c, ∀ z, B (T • z) + (A z + B z) * (-1) = c := by
    have h3 : HasD (fun z ↦ (A z + B z) * (-1)) fun z ↦ (formV z + formW z) * (-1) :=
      fun z ↦ ((hAD.add hBD) z).mul_const (-1)
    have h4 := hBD.comp_T.add h3
    simp only [fun z : ℍ ↦ formW_add_one (coe_T_smul z), mul_neg, mul_one, add_neg_cancel] at h4
    simpa only [mul_neg, mul_one] using h4.const
  have hBT : ∀ z, B (T • z) = A z + B z + c := fun z ↦ by linear_combination hc z
  -- the constant does not vanish
  have hc0 : c ≠ 0 := by
    intro h0
    have h3 : ∀ᶠ z in atImInfty, ‖formW z - 1‖ < 1 / 2 := by
      have := (tendsto_formW.sub_const 1).norm
      rw [sub_self, norm_zero] at this
      exact this.eventually_lt_const (by norm_num)
    rw [Filter.Eventually, atImInfty_mem] at h3
    obtain ⟨Y, hY⟩ := h3
    set Y' := max Y 1 with hY'
    have hY'0 : 0 < Y' := lt_of_lt_of_le one_pos (le_max_right _ _)
    let z : ℍ := ⟨Y' * Complex.I, by simpa using hY'0⟩
    have h4 : B (T • T • z) = B z := by rw [hBT, hBT, hAT, h0]; ring
    have h5 : ‖((B ∘ ofComplex) (z + 2) - (z + 2)) - ((B ∘ ofComplex) z - z)‖ ≤
        1 / 2 * ‖((z : ℂ) + 2) - z‖ := by
      have hcv : Convex ℝ {w : ℂ | Y' ≤ w.im} := convex_halfSpace_im_ge Y'
      refine hcv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun w ↦ (B ∘ ofComplex) w - w) (f' := fun w ↦ formW (ofComplex w) - 1)
        (fun w hw ↦ ?_) (fun w hw ↦ ?_) ?_ ?_
      · have hw0 : 0 < w.im := hY'0.trans_le hw
        rw [ofComplex_apply_of_im_pos hw0]
        exact ((hBD ⟨w, hw0⟩).sub (hasDerivAt_id w)).hasDerivWithinAt
      · have hw0 : 0 < w.im := hY'0.trans_le hw
        rw [ofComplex_apply_of_im_pos hw0]
        exact (hY ⟨w, hw0⟩ ((le_max_left _ _).trans hw)).le
      · change Y' ≤ (Y' * Complex.I : ℂ).im; simp
      · change Y' ≤ (Y' * Complex.I + 2 : ℂ).im; simp
    have h6 : (z : ℂ) + 2 = ((T • T • z : ℍ) : ℂ) := by rw [coe_T_smul, coe_T_smul]; ring
    have h7 : ((B ∘ ofComplex) (z + 2) - (z + 2)) - ((B ∘ ofComplex) z - z) = -2 := by
      rw [h6, comp_ofComplex, comp_ofComplex, h4, ← h6]; ring
    rw [h7, add_sub_cancel_left, norm_neg] at h5
    norm_num at h5
  -- growth
  obtain ⟨C₁, hC₁, m₁, hb₁⟩ := hAD.bound_fd umod_form.1
  obtain ⟨C₂, hC₂, m₂, hb₂⟩ := hBD.bound_fd umod_form.2
  have hAn : ∀ (n : ℤ) z, ‖A (T ^ n • z)‖ = ‖A z‖ := by
    intro n z
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_comm, zpow_add, zpow_one, mul_smul, hAT, norm_neg, ih]
    | pred n ih =>
      rw [← ih, ← norm_neg, ← hAT, smul_smul, ← zpow_one_add]
      congr 3; ring_nf
  have hBn : ∀ (n : ℤ) z, ‖B (T ^ n • z)‖ ≤ ‖B z‖ + |(n : ℝ)| * (‖A z‖ + ‖c‖) := by
    intro n z
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, mul_smul, hBT]
      have h3 : ‖A (T ^ (n : ℤ) • z) + B (T ^ (n : ℤ) • z) + c‖ ≤
          ‖A z‖ + ‖B (T ^ (n : ℤ) • z)‖ + ‖c‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact (norm_add_le _ _).trans (by rw [hAn])
      push_cast at ih ⊢
      rw [abs_of_nonneg (by positivity)] at ih ⊢
      linarith
    | pred n ih =>
      have h3 : T • T ^ (-(n : ℤ) - 1) • z = T ^ (-(n : ℤ)) • z := by
        rw [smul_smul, ← zpow_one_add]; congr 2; ring
      have h4 : B (T ^ (-(n : ℤ) - 1) • z) = B (T ^ (-(n : ℤ)) • z) -
          A (T ^ (-(n : ℤ) - 1) • z) - c := by
        rw [← h3, hBT]; ring
      have h5 : ‖B (T ^ (-(n : ℤ) - 1) • z)‖ ≤ ‖B (T ^ (-(n : ℤ)) • z)‖ + ‖A z‖ + ‖c‖ := by
        rw [h4]
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact (norm_sub_le _ _).trans (by rw [hAn])
      have h6 : |((-(n : ℤ) - 1 : ℤ) : ℝ)| = n + 1 := by
        push_cast
        rw [show -(n : ℝ) - 1 = -(n + 1) by ring, abs_neg, abs_of_nonneg (by positivity)]
      have h7 : |((-(n : ℤ) : ℤ) : ℝ)| = n := by push_cast; rw [abs_neg]; simp
      rw [h6]; rw [h7] at ih
      linarith
  have hU := umod_pair (f := A) (g := B) (κ := 0) (b := 1) (m := m₁ + m₂)
    (C := C₁ + C₂ + ‖c‖ + 1) (by positivity) (fun z ↦ ?_) (fun z n ↦ ?_) (fun z hz ↦ ?_)
  · exact ⟨A, B, c, hc0, hAD.hol, hBD.hol, hU.1, hU.2, hAT, hBT, hAS, hBS⟩
  · rw [hAS, hBS, norm_neg, norm_neg, pow_zero, one_mul]
    have : 0 ≤ (C₁ + C₂ + ‖c‖ + 1) * size z ^ (m₁ + m₂) := by
      have := size_nonneg z; positivity
    linarith
  · rw [hAn, pow_one]
    refine (add_le_add_right (hBn n z) _).trans ?_
    have h3 := norm_nonneg (A z)
    have h4 := norm_nonneg (B z)
    have h5 := norm_nonneg c
    have h6 := abs_nonneg (n : ℝ)
    have h7 : 1 ≤ size z ^ (m₁ + m₂) := one_le_size_pow z _
    set a := |(n : ℝ)|
    set X := ‖A z‖ + ‖B z‖ with hX
    have h8 : ‖A z‖ + (‖B z‖ + a * (‖A z‖ + ‖c‖)) ≤ (1 + a) * X + ‖c‖ * (1 + a) := by
      rw [hX]; nlinarith [mul_nonneg h6 h4]
    refine h8.trans ?_
    have h9 : (1 + a) * X ≤ (C₁ + C₂ + ‖c‖ + 1) * (1 + a) * X := by
      have : 0 ≤ (1 + a) * X := by positivity
      nlinarith
    have h10 : ‖c‖ * (1 + a) ≤ (C₁ + C₂ + ‖c‖ + 1) * (1 + a) * size z ^ (m₁ + m₂) := by
      calc ‖c‖ * (1 + a) = ‖c‖ * (1 + a) * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr; linarith
    linarith
  · have h3 : C₁ * size z ^ m₁ ≤ C₁ * size z ^ (m₁ + m₂) :=
      mul_le_mul_of_nonneg_left (size_pow_le_size_pow z (by omega)) hC₁
    have h4 : C₂ * size z ^ m₂ ≤ C₂ * size z ^ (m₁ + m₂) :=
      mul_le_mul_of_nonneg_left (size_pow_le_size_pow z (by omega)) hC₂
    have h5 : 0 ≤ (‖c‖ + 1) * size z ^ (m₁ + m₂) := by have := size_nonneg z; positivity
    linarith [hb₁ z hz, hb₂ z hz]

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
