/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import MathlibExt.Analysis.CKMRVInterpolation.Internal.System
import Mathlib.NumberTheory.ModularForms.Bounds
import MathlibExt.Analysis.CKMRVInterpolation.Internal.Bergman
import MathlibExt.Analysis.CKMRVInterpolation.Internal.GrowthRecursion
import MathlibExt.NumberTheory.ModularForms.GammaFundamentalSet

/-!
# Holomorphic solutions of the functional equations

Let the right-hand sides of the functional equations form a moderate family of holomorphic functions
compatible with the inversion. The Bergman projection of high weight, applied to the products of
moderate measurable solutions and a power `Δ ^ N` of the discriminant, gives a moderate family of
holomorphic functions `Y` such that the quotients `Y / Δ ^ N` are solutions. The growth of these
quotients themselves is not controlled.
-/

open UpperHalfPlane ModularGroup MeasureTheory
open scoped Manifold

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

@[expose] public section

-- Holomorphic functions on the upper half-plane.
def Hol (f : ℍ → ℂ) : Prop := DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im}

end

public section

namespace Hol

variable {f g : ℍ → ℂ}

-- The restriction of a function which is holomorphic for `Im z > 0` is holomorphic.
lemma of_eq {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z | 0 < z.im}) (h : ∀ z : ℍ, f z = F z) :
    Hol f := by
  refine hF.congr fun w hw ↦ ?_
  rw [Set.mem_ofPred_eq] at hw
  rw [Function.comp_apply, h, ofComplex_apply_of_im_pos hw]

-- The predicate `Hol` is Mathlib's notion of a holomorphic function on the upper half-plane.
lemma iff_mdifferentiable : Hol f ↔ MDiff f := UpperHalfPlane.mdifferentiable_iff.symm

-- A holomorphic function is continuous.
lemma continuous (hf : Hol f) : Continuous f := by
  have h1 : f = fun z : ℍ ↦ (f ∘ ofComplex) (z : ℂ) := by
    funext z; exact (comp_ofComplex f z).symm
  rw [h1]
  exact hf.continuousOn.comp_continuous continuous_coe fun z ↦ z.im_pos

private lemma const (c : ℂ) : Hol fun _ ↦ c :=
  of_eq (F := fun _ ↦ c) (differentiableOn_const c) fun _ ↦ rfl

-- The function `z` is holomorphic.
lemma id : Hol fun z ↦ (z : ℂ) := of_eq differentiableOn_id fun _ ↦ rfl

-- The sum of two holomorphic functions is holomorphic.
lemma add (hf : Hol f) (hg : Hol g) : Hol fun z ↦ f z + g z := DifferentiableOn.add hf hg

-- The difference of two holomorphic functions is holomorphic.
lemma sub (hf : Hol f) (hg : Hol g) : Hol fun z ↦ f z - g z := DifferentiableOn.sub hf hg

-- The product of two holomorphic functions is holomorphic.
lemma mul (hf : Hol f) (hg : Hol g) : Hol fun z ↦ f z * g z := DifferentiableOn.mul hf hg

-- A constant multiple of a holomorphic function is holomorphic.
lemma const_mul (hf : Hol f) (c : ℂ) : Hol fun z ↦ c * f z := (const c).mul hf

-- The powers of a holomorphic function are holomorphic.
lemma pow (hf : Hol f) (n : ℕ) : Hol fun z ↦ f z ^ n := DifferentiableOn.pow hf n

-- The inverse of a holomorphic function without zeros is holomorphic.
lemma inv (hf : Hol f) (h : ∀ z, f z ≠ 0) : Hol fun z ↦ (f z)⁻¹ :=
  DifferentiableOn.inv hf fun _ _ ↦ h _

-- The quotient of a holomorphic function by one without zeros is holomorphic.
lemma div (hf : Hol f) (hg : Hol g) (h : ∀ z, g z ≠ 0) : Hol fun z ↦ f z / g z :=
  DifferentiableOn.div hf hg fun _ _ ↦ h _

-- The function `z⁻ⁿ` is holomorphic.
lemma inv_coe_pow (n : ℕ) : Hol fun z ↦ ((z : ℂ) ^ n)⁻¹ :=
  (id.pow n).inv fun z ↦ pow_ne_zero n (ne_zero z)

-- The composition of a holomorphic function with the inversion `z ↦ -1/z` is holomorphic.
lemma comp_S (hf : Hol f) : Hol fun z ↦ f (S • z) := by
  have h : ∀ w : ℂ, 0 < w.im → 0 < (-w⁻¹).im := by
    intro w hw
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hw)
  have h1 : DifferentiableOn ℂ (fun w ↦ (f ∘ ofComplex) (-w⁻¹)) {z | 0 < z.im} := by
    refine DifferentiableOn.comp (g := f ∘ ofComplex) hf ?_ h
    exact (differentiableOn_id.inv fun w hw h0 ↦ by
      rw [Set.mem_ofPred_eq, show w = 0 from h0] at hw; simp at hw).neg
  refine of_eq h1 fun z ↦ ?_
  rw [← coe_S_smul, comp_ofComplex]

private lemma comp_T_zpow (hf : Hol f) (n : ℤ) : Hol fun z ↦ f (T ^ n • z) := by
  have h1 : DifferentiableOn ℂ (fun w ↦ (f ∘ ofComplex) (w + n)) {z | 0 < z.im} :=
    DifferentiableOn.comp (g := f ∘ ofComplex) hf (by fun_prop) fun w hw ↦ by simpa using hw
  refine of_eq h1 fun z ↦ ?_
  rw [← coe_T_zpow_smul_eq, comp_ofComplex]

-- The composition of a holomorphic function with the translation `z ↦ z + 1` is holomorphic.
lemma comp_T (hf : Hol f) : Hol fun z ↦ f (T • z) := by simpa using hf.comp_T_zpow 1

-- The third function of a holomorphic function is holomorphic.
lemma third (hf : Hol f) (k : ℕ) : Hol (Internal.third k f) := (inv_coe_pow k).mul hf.comp_T.comp_S

end Hol

/-! ### The discriminant -/

private lemma denom_T (z : ℍ) : denom T z = 1 := by
  rw [ModularGroup.denom_apply]; simp [ModularGroup.T]

-- The discriminant has the same value at `z + 1` as at `z`.
lemma discriminant_T_smul (z : ℍ) :
    ModularForm.discriminant (T • z) = ModularForm.discriminant z := by
  have h := congrFun ModularForm.discriminant_T_invariant z
  rw [ModularForm.SL_slash_apply, denom_T] at h
  simpa using h

-- The value of the discriminant at `-1/z` is `z¹²` times its value at `z`.
lemma discriminant_S_smul (z : ℍ) :
    ModularForm.discriminant (S • z) = (z : ℂ) ^ 12 * ModularForm.discriminant z := by
  have h := congrFun ModularForm.discriminant_S_invariant z
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S,
    show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast] at h
  have hz : (z : ℂ) ^ 12 ≠ 0 := pow_ne_zero 12 (ne_zero z)
  rw [← h, mul_comm, inv_mul_cancel_right₀ hz]

-- The discriminant is holomorphic.
lemma hol_discriminant : Hol ModularForm.discriminant :=
  Hol.iff_mdifferentiable.mpr CuspForm.discriminant.holo'

private lemma norm_discriminant_le : ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℍ,
    ‖ModularForm.discriminant z‖ * z.im ^ 6 ≤ D := by
  obtain ⟨D, hD⟩ := CuspFormClass.exists_bound CuspForm.discriminant
  have h : ∀ z : ℍ, ‖ModularForm.discriminant z‖ * z.im ^ 6 ≤ D := by
    intro z
    have h1 := hD z
    rw [show ((12 : ℤ) / 2 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      le_div_iff₀ (pow_pos z.im_pos 6)] at h1
    exact h1
  exact ⟨D, le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg UpperHalfPlane.I.im_pos.le 6))
    (h UpperHalfPlane.I), h⟩

/-! ### Projection of the measurable solutions -/

private lemma bergmanBound_mul_discriminant {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ z : ℍ, ‖ModularForm.discriminant z‖ * z.im ^ 6 ≤ D) {G : ℍ → ℂ}
    (hG : AEStronglyMeasurable G) {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (hb : ∀ z, ‖G z‖ ≤ C * size z ^ m)
    (j N : ℕ) :
    BergmanBound (j + 6 * N) (m + j) (D ^ N * C)
      (fun z ↦ ModularForm.discriminant z ^ N * G z) := by
  constructor
  · exact ((hol_discriminant.pow N).continuous.aestronglyMeasurable).mul hG
  · intro z
    have hz := z.im_pos
    have hs := size_nonneg z
    calc ‖ModularForm.discriminant z ^ N * G z‖ * z.im ^ (j + 6 * N)
        = (‖ModularForm.discriminant z‖ * z.im ^ 6) ^ N * (‖G z‖ * z.im ^ j) := by
          rw [norm_mul, norm_pow, mul_pow, pow_add, pow_mul]; ring
      _ ≤ D ^ N * (C * size z ^ m * size z ^ j) := by
          have h1 : (‖ModularForm.discriminant z‖ * z.im ^ 6) ^ N ≤ D ^ N :=
            pow_le_pow_left₀ (by positivity) (hD z) N
          have h2 : ‖G z‖ * z.im ^ j ≤ C * size z ^ m * size z ^ j :=
            mul_le_mul (hb z) (pow_le_pow_left₀ hz.le (im_le_size z) j) (by positivity)
              (by positivity)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by rw [pow_add]; ring

-- Let `k` be even and `ε ^ 2 = 1`, and let the right-hand sides `g i` form a moderate family of
-- holomorphic functions compatible with the inversion. Then there are a number `N` and a moderate
-- family of holomorphic functions `Y i` such that the `Y i / Δ ^ N` solve the functional equations.
theorem exists_hol_solution {ι : Type*} {k : ℕ} {ε : ℂ} (hk : Even k) (hε : ε ^ 2 = 1)
    {g : ι → ℍ → ℂ} (hh : ∀ i, Hol (g i)) (hc : ∀ i, Compat k ε (g i)) (hg : UMod g) :
    ∃ N : ℕ, ∃ Y : ι → ℍ → ℂ, (∀ i, Hol (Y i)) ∧ UMod Y ∧
      ∀ i z, SolAt k ε (g i) (fun z ↦ Y i z / ModularForm.discriminant z ^ N) z := by
  obtain ⟨F, hFm, hFU, hF⟩ :=
    exists_umod_measurable_solution hk hε (fun i ↦ (hh i).continuous.measurable) hc hg
  obtain ⟨D, hD0, hD⟩ := norm_discriminant_le
  obtain ⟨j, hj⟩ := hk
  have hj2 : k = 2 * j := by omega
  -- a common exponent for the growth of the functions involved
  obtain ⟨m₁, h₁⟩ := hFU.exists_exponent
  obtain ⟨m₂, h₂⟩ := hFU.comp_T.exists_exponent
  obtain ⟨m₃, h₃⟩ := hFU.comp_T.comp_T.exists_exponent
  obtain ⟨m₄, h₄⟩ := hg.exists_exponent
  set m := m₁ + m₂ + m₃ + m₄ with hm
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ m (by omega)
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ m (by omega)
  obtain ⟨C₃, hC₃, h₃⟩ := h₃ m (by omega)
  obtain ⟨C₄, hC₄, h₄⟩ := h₄ m (by omega)
  set N := m + 2 with hN
  set κ := j + 6 * N with hκ
  have hκm : (m + j) + 2 ≤ κ := by omega
  have hκ2 : 2 * κ = k + 12 * N := by omega
  set c := bergmanConst κ with hcdef
  have hc0 : c ≠ 0 := bergmanConst_ne_zero (by omega)
  set P : (ℍ → ℂ) → ℍ → ℂ := fun G t ↦
    c⁻¹ * bergmanIntegral (2 * κ) (fun z ↦ ModularForm.discriminant z ^ N * G z) t with hP
  have hmF : ∀ i, AEStronglyMeasurable (F i) := fun i ↦ (hFm i).aestronglyMeasurable
  have hmF1 : ∀ i, AEStronglyMeasurable fun z ↦ F i (T • z) := fun i ↦
    ((hFm i).comp (measurable_const_smul T)).aestronglyMeasurable
  have hmF2 : ∀ i, AEStronglyMeasurable fun z ↦ F i (T • T • z) := fun i ↦
    ((hFm i).comp ((measurable_const_smul T).comp (measurable_const_smul T))).aestronglyMeasurable
  have hmg : ∀ i, AEStronglyMeasurable (g i) := fun i ↦ (hh i).continuous.aestronglyMeasurable
  have b₁ := fun i ↦ bergmanBound_mul_discriminant hD0 hD (hmF i) hC₁ (h₁ i) j N
  have b₂ := fun i ↦ bergmanBound_mul_discriminant hD0 hD (hmF1 i) hC₂ (h₂ i) j N
  have b₃ := fun i ↦ bergmanBound_mul_discriminant hD0 hD (hmF2 i) hC₃ (h₃ i) j N
  have b₄ := fun i ↦ bergmanBound_mul_discriminant hD0 hD (hmg i) hC₄ (h₄ i) j N
  have hPT : ∀ (G : ℍ → ℂ) (z : ℍ), P G (T • z) = P (fun w ↦ G (T • w)) z := by
    intro G z
    simp only [hP, bergmanIntegral_T_smul, discriminant_T_smul]
  have hPS : ∀ (G : ℍ → ℂ) (z : ℍ), P G (S • z) =
      (z : ℂ) ^ (2 * κ) * P (fun w ↦ ((w : ℂ) ^ k)⁻¹ * G (S • w)) z := by
    intro G z
    simp only [hP, bergmanIntegral_S_smul, discriminant_S_smul]
    have h5 : ∀ w : ℍ, ((w : ℂ) ^ (2 * κ))⁻¹ *
        (((w : ℂ) ^ 12 * ModularForm.discriminant w) ^ N * G (S • w)) =
        ModularForm.discriminant w ^ N * (((w : ℂ) ^ k)⁻¹ * G (S • w)) := by
      intro w
      have hw : (w : ℂ) ≠ 0 := ne_zero w
      rw [hκ2, pow_add, mul_pow, ← pow_mul]
      field_simp
    simp only [h5]
    ring
  refine ⟨N, fun i ↦ P (F i), fun i ↦ ?_, ?_, fun i z ↦ ⟨?_, ?_⟩⟩
  · -- holomorphy
    exact Hol.of_eq ((differentiableOn_bergmanIntegral hκm (b₁ i)).const_mul c⁻¹) fun _ ↦ rfl
  · -- growth
    refine ⟨‖c⁻¹‖ * (D ^ N * C₁ * ∫ z : ℍ, (size z ^ 2)⁻¹), (m + j) + κ, fun i z ↦ ?_⟩
    have h5 := norm_bergmanIntegral_le hκm (b₁ i) z
    have hz := z.im_pos
    have h6 : (z.im ^ κ)⁻¹ ≤ size z ^ κ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hz.le) (inv_im_le_size z) κ
    have hI : 0 ≤ ∫ z : ℍ, (size z ^ 2)⁻¹ := integral_nonneg fun z ↦ by positivity
    have hs := size_nonneg z
    simp only [hP, norm_mul]
    calc ‖c⁻¹‖ * ‖bergmanIntegral (2 * κ) (fun z ↦ ModularForm.discriminant z ^ N * F i z) z‖
        ≤ ‖c⁻¹‖ * (D ^ N * C₁ * (∫ z : ℍ, (size z ^ 2)⁻¹) * size z ^ (m + j) * (z.im ^ κ)⁻¹) := by
          gcongr
          rwa [← div_eq_mul_inv, le_div_iff₀ (pow_pos hz κ)]
      _ ≤ ‖c⁻¹‖ * (D ^ N * C₁ * (∫ z : ℍ, (size z ^ 2)⁻¹) * size z ^ (m + j) * size z ^ κ) := by
          gcongr
      _ = _ := by rw [pow_add]; ring
  · -- the shifts
    have h5 : P (F i) (T • T • z) - 2 * P (F i) (T • z) + P (F i) z = 0 := by
      rw [hPT, hPT, hPT]
      simp only [hP, bergmanIntegral]
      have i₁ := integrable_bergman hκm (b₁ i) z
      have i₂ := integrable_bergman hκm (b₂ i) z
      have i₃ := integrable_bergman hκm (b₃ i) z
      have h6 : ∫ w, ((ModularForm.discriminant w ^ N * F i (T • T • w)) * bergmanKernel (2 * κ) z w
          - 2 * ((ModularForm.discriminant w ^ N * F i (T • w)) * bergmanKernel (2 * κ) z w)
          + (ModularForm.discriminant w ^ N * F i w) * bergmanKernel (2 * κ) z w) = 0 := by
        rw [← integral_zero ℍ ℂ]
        refine integral_congr_ae ?_
        filter_upwards [hF i] with w hw
        have := hw.shift
        linear_combination ModularForm.discriminant w ^ N * bergmanKernel (2 * κ) z w * this
      rw [integral_add (f := fun w ↦ ModularForm.discriminant w ^ N * F i (T • T • w) *
          bergmanKernel (2 * κ) z w - 2 * (ModularForm.discriminant w ^ N * F i (T • w) *
          bergmanKernel (2 * κ) z w)) (i₃.sub (i₂.const_mul 2)) i₁,
        integral_sub i₃ (i₂.const_mul 2), integral_const_mul] at h6
      linear_combination c⁻¹ * h6
    simp only [discriminant_T_smul]
    linear_combination (ModularForm.discriminant z ^ N)⁻¹ * h5
  · -- the inversion
    have h5 : P (fun w ↦ ((w : ℂ) ^ k)⁻¹ * F i (S • w)) z =
        ModularForm.discriminant z ^ N * g i z - ε * P (F i) z := by
      have i₁ := integrable_bergman hκm (b₁ i) z
      have i₄ := integrable_bergman hκm (b₄ i) z
      have h6 := bergmanIntegral_of_holomorphic hκm (b₄ i) ((hol_discriminant.pow N).mul (hh i)) z
      have h7 : bergmanIntegral (2 * κ) (fun w ↦ ModularForm.discriminant w ^ N *
          (((w : ℂ) ^ k)⁻¹ * F i (S • w))) z =
          bergmanIntegral (2 * κ) (fun w ↦ ModularForm.discriminant w ^ N * g i w) z -
          ε * bergmanIntegral (2 * κ) (fun w ↦ ModularForm.discriminant w ^ N * F i w) z := by
        simp only [bergmanIntegral]
        rw [← integral_const_mul, ← integral_sub i₄ (i₁.const_mul ε)]
        refine integral_congr_ae ?_
        filter_upwards [hF i] with w hw
        have hw0 : (w : ℂ) ^ k ≠ 0 := pow_ne_zero k (ne_zero w)
        rw [hw.inv]
        field_simp
      simp only [hP]
      rw [h7, h6, ← hcdef]
      field_simp
    have hz0 : (z : ℂ) ≠ 0 := ne_zero z
    have hΔ := ModularForm.discriminant_ne_zero z
    simp only
    rw [hPS, h5, discriminant_S_smul, hκ2, pow_add, mul_pow, ← pow_mul]
    field_simp

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
