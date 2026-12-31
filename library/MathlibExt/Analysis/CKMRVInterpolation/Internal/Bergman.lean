/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import MathlibExt.Analysis.CKMRVInterpolation.Internal.Growth
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import MathlibExt.NumberTheory.ModularForms.FundamentalDomainExactVolume

/-!
# The Bergman projection on the upper half-plane

For `κ ≥ m + 2`, the integral operator with kernel `(Im z)^(2 κ) (τ - z̄)^(-2 κ)` against the
invariant measure is defined on the almost everywhere strongly measurable functions `f` with
`|f| (Im z)^κ ≤ C size^m` (`BergmanBound`). Its values are holomorphic and satisfy a bound of the
same form, it commutes with the actions of weight `2 κ` of the generators of the modular group, and
it multiplies the holomorphic functions among them by a nonzero constant.
-/

open UpperHalfPlane hiding I I_re I_im
open ModularGroup MeasureTheory Complex
open scoped MatrixGroups ComplexConjugate Real

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

@[expose] public section

-- The kernel of the Bergman projection of weight `n`, as a function of `t` in the complex plane.
noncomputable def bergmanKernel (n : ℕ) (t : ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) ^ n / (t - conj (z : ℂ)) ^ n

-- The integral of a function against the kernel of the Bergman projection of weight `n`.
noncomputable def bergmanIntegral (n : ℕ) (f : ℍ → ℂ) (t : ℂ) : ℂ := ∫ z, f z * bergmanKernel n t z

-- The constant by which the Bergman integral of weight `2 κ` multiplies holomorphic functions
-- (`bergmanIntegral_of_holomorphic`).
noncomputable def bergmanConst (κ : ℕ) : ℂ :=
  bergmanIntegral (2 * κ) (fun z ↦ (2 * I / (z + I)) ^ (2 * κ)) I

-- The functions on which the Bergman projection of weight `2 κ` is studied, for `κ ≥ m + 2`:
-- almost everywhere strongly measurable functions `f` with `|f| (Im z)^κ ≤ C size^m`.
structure BergmanBound (κ m : ℕ) (C : ℝ) (f : ℍ → ℂ) : Prop where
  meas : AEStronglyMeasurable f
  bound : ∀ z, ‖f z‖ * z.im ^ κ ≤ C * size z ^ m

end

public section

variable {κ m : ℕ} {C : ℝ} {f : ℍ → ℂ}

/-! ### Convergence -/

private lemma sub_conj_ne_zero {t : ℂ} (ht : 0 < t.im) (z : ℍ) : t - conj (z : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp only [sub_im, conj_im, zero_im, coe_im] at h1
  linarith [z.im_pos]

private lemma normSq_sub_conj (t z : ℍ) :
    ‖(t : ℂ) - conj (z : ℂ)‖ ^ 2 = 2 * t.im * z.im * (1 + Real.cosh (dist t z)) := by
  have ht := t.im_ne_zero
  have hz := z.im_ne_zero
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, cosh_dist']
  simp only [sub_re, conj_re, coe_re, sub_im, conj_im, coe_im]
  field_simp
  ring

-- The size of the kernel in terms of the hyperbolic distance.
private lemma norm_kernel_mul_im_pow_le (κ : ℕ) (t z : ℍ) :
    ‖bergmanKernel (2 * κ) t z‖ * t.im ^ κ ≤ z.im ^ κ * ((2 * Real.cosh (dist t z)) ^ κ)⁻¹ := by
  have h1 := normSq_sub_conj t z
  have ht := t.im_pos
  have hz := z.im_pos
  have hc : 0 < Real.cosh (dist t z) := Real.cosh_pos _
  rw [bergmanKernel, norm_div, norm_pow, norm_pow, pow_mul, pow_mul, h1, Complex.norm_real,
    Real.norm_of_nonneg hz.le, ← div_pow, ← inv_pow, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2 : z.im * (2 * Real.cosh (dist t z))⁻¹ *
      (2 * t.im * z.im * (1 + Real.cosh (dist t z))) =
      z.im ^ 2 * t.im * ((1 + Real.cosh (dist t z)) / Real.cosh (dist t z)) := by
    field_simp
  rw [h2]
  have h3 : 1 ≤ (1 + Real.cosh (dist t z)) / Real.cosh (dist t z) := by
    rw [le_div_iff₀ hc]; linarith
  have h4 : 0 ≤ z.im ^ 2 * t.im := by positivity
  nlinarith

private lemma integrable_size_sq_inv : Integrable fun z : ℍ ↦ (size z ^ 2)⁻¹ := by
  rw [volume_def]
  have hm : Measurable fun z : ℍ ↦ (1 / NNReal.mk z.im z.im_pos.le) ^ 2 := by
    have : Measurable fun z : ℍ ↦ NNReal.mk z.im z.im_pos.le :=
      (UpperHalfPlane.continuous_im.measurable).subtype_mk
    exact (measurable_const.div this).pow_const 2
  rw [integrable_withDensity_iff_integrable_smul hm]
  have h1 : (fun z : ℍ ↦ (1 / NNReal.mk z.im z.im_pos.le) ^ 2 • (size z ^ 2)⁻¹) =
      (fun w : ℂ ↦ ((1 + Complex.normSq w) ^ 2)⁻¹) ∘ UpperHalfPlane.coe := by
    funext z
    have hz := z.im_ne_zero
    rw [NNReal.smul_def, size_eq, Function.comp_apply]
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk, smul_eq_mul]
    field_simp
  rw [h1, ← measurableEmbedding_coe.integrable_map_iff, measurableEmbedding_coe.map_comap]
  apply Integrable.integrableOn
  have h2 : Integrable (fun w : ℂ ↦ 16 * (1 + ‖w‖) ^ (-(4 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul 16
  refine h2.mono' (by fun_prop) (Filter.Eventually.of_forall fun w ↦ ?_)
  have hw := norm_nonneg w
  rw [Real.norm_of_nonneg (by positivity), Complex.normSq_eq_norm_sq,
    show -(4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div,
    div_le_iff₀ (by norm_num)]
  have h3 : (1 + ‖w‖) ^ 2 ≤ 2 * (1 + ‖w‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖w‖)]
  have h4 : 0 ≤ (1 + ‖w‖) ^ 2 := by positivity
  nlinarith

private lemma measurePreserving_smul_SL (g : SL(2, ℝ)) : MeasurePreserving (fun z : ℍ ↦ g • z) :=
  measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) volume

private lemma measurableEmbedding_smul_SL (g : SL(2, ℝ)) :
    MeasurableEmbedding (fun z : ℍ ↦ g • z) :=
  (IsometryEquiv.constSMul (X := ℍ) g).toHomeomorph.measurableEmbedding

private lemma integral_comp_smul_SL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SL(2, ℝ)) (f : ℍ → E) : ∫ z : ℍ, f (g • z) = ∫ z : ℍ, f z :=
  (measurePreserving_smul_SL g).integral_comp (measurableEmbedding_smul_SL g) f

-- The function `z ↦ (2 cosh d(t, z))^(-2)` and its integral, which does not depend on `t`.
private lemma integral_cosh_sq_inv (t : ℍ) :
    Integrable (fun z : ℍ ↦ ((2 * Real.cosh (dist t z)) ^ 2)⁻¹) ∧
      ∫ z : ℍ, ((2 * Real.cosh (dist t z)) ^ 2)⁻¹ = ∫ z : ℍ, (size z ^ 2)⁻¹ := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) t UpperHalfPlane.I
  have h1 : (fun z : ℍ ↦ ((2 * Real.cosh (dist t z)) ^ 2)⁻¹) =
      (fun z : ℍ ↦ (size z ^ 2)⁻¹) ∘ fun z ↦ g • z := by
    funext z
    rw [Function.comp_apply, size, dist_comm, ← hg, dist_smul]
  rw [h1]
  exact ⟨((measurePreserving_smul_SL g).integrable_comp_emb (measurableEmbedding_smul_SL g)).mpr
    integrable_size_sq_inv, integral_comp_smul_SL g fun z ↦ (size z ^ 2)⁻¹⟩

private lemma nonneg_of_bound (hf : BergmanBound κ m C f) : 0 ≤ C := by
  have h := hf.bound UpperHalfPlane.I
  have h1 : 0 ≤ ‖f UpperHalfPlane.I‖ * UpperHalfPlane.I.im ^ κ :=
    mul_nonneg (norm_nonneg _) (pow_nonneg (UpperHalfPlane.im_pos _).le _)
  by_contra h2
  push Not at h2
  have := mul_neg_of_neg_of_pos h2 (pow_pos (size_pos UpperHalfPlane.I) m)
  linarith

-- The integrand of the Bergman projection is dominated by an integrable function.
private lemma norm_integrand_le (hκ : m + 2 ≤ κ) (hf : BergmanBound κ m C f) (t z : ℍ) :
    ‖f z * bergmanKernel (2 * κ) t z‖ * t.im ^ κ ≤
      C * size t ^ m * ((2 * Real.cosh (dist t z)) ^ 2)⁻¹ := by
  have hC := nonneg_of_bound hf
  set c := 2 * Real.cosh (dist t z) with hc
  have hc1 : 1 ≤ c := by
    have := Real.one_le_cosh (dist t z)
    rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have h1 := norm_kernel_mul_im_pow_le κ t z
  have h2 : size z ≤ c * size t := by
    rw [hc, dist_comm]; exact size_le_mul_size z t
  have hs := size_nonneg t
  calc ‖f z * bergmanKernel (2 * κ) t z‖ * t.im ^ κ
      = ‖f z‖ * (‖bergmanKernel (2 * κ) t z‖ * t.im ^ κ) := by rw [norm_mul]; ring
    _ ≤ ‖f z‖ * (z.im ^ κ * (c ^ κ)⁻¹) := by gcongr
    _ = ‖f z‖ * z.im ^ κ * (c ^ κ)⁻¹ := by ring
    _ ≤ C * size z ^ m * (c ^ κ)⁻¹ :=
        mul_le_mul_of_nonneg_right (hf.bound z) (by positivity)
    _ ≤ C * (c * size t) ^ m * (c ^ (m + 2))⁻¹ := by
        have h3 : size z ^ m ≤ (c * size t) ^ m := pow_le_pow_left₀ (size_nonneg z) h2 m
        have h4 : (c ^ κ)⁻¹ ≤ (c ^ (m + 2))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ hc1 hκ)
        gcongr
    _ = _ := by
        rw [mul_pow, pow_add]
        field_simp

private lemma measurable_kernel (n : ℕ) (t : ℂ) : Measurable (bergmanKernel n t) := by
  unfold bergmanKernel
  have h1 : Measurable fun z : ℍ ↦ (z.im : ℂ) :=
    Complex.measurable_ofReal.comp UpperHalfPlane.continuous_im.measurable
  have h2 : Measurable fun z : ℍ ↦ conj (z : ℂ) :=
    Complex.continuous_conj.measurable.comp measurable_coe
  exact (h1.pow_const n).div ((measurable_const.sub h2).pow_const n)

-- For `κ ≥ m + 2`, the integrand of the Bergman integral is integrable.
lemma integrable_bergman (hκ : m + 2 ≤ κ) (hf : BergmanBound κ m C f) (t : ℍ) :
    Integrable fun z ↦ f z * bergmanKernel (2 * κ) t z := by
  have ht : 0 < t.im ^ κ := pow_pos t.im_pos κ
  refine (((integral_cosh_sq_inv t).1.const_mul (C * size t ^ m)).const_mul (t.im ^ κ)⁻¹).mono'
    (hf.meas.mul (measurable_kernel _ _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  exact norm_integrand_le hκ hf t z

-- For `κ ≥ m + 2`, the Bergman integral satisfies a bound of the same form as the function.
lemma norm_bergmanIntegral_le (hκ : m + 2 ≤ κ) (hf : BergmanBound κ m C f) (t : ℍ) :
    ‖bergmanIntegral (2 * κ) f t‖ * t.im ^ κ ≤
      C * (∫ z : ℍ, (size z ^ 2)⁻¹) * size t ^ m := by
  have ht : 0 < t.im ^ κ := pow_pos t.im_pos κ
  rw [← le_div_iff₀ ht]
  have h1 : ‖bergmanIntegral (2 * κ) f t‖ ≤
      ∫ z : ℍ, (t.im ^ κ)⁻¹ * (C * size t ^ m * ((2 * Real.cosh (dist t z)) ^ 2)⁻¹) :=
    norm_integral_le_of_norm_le
      (((integral_cosh_sq_inv t).1.const_mul (C * size t ^ m)).const_mul (t.im ^ κ)⁻¹)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [← div_eq_inv_mul, le_div_iff₀ ht]
        exact norm_integrand_le hκ hf t z)
  refine h1.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul, (integral_cosh_sq_inv t).2]
  field_simp

/-! ### Holomorphy -/

-- For `κ ≥ m + 2`, the Bergman integral is holomorphic on the upper half-plane.
lemma differentiableOn_bergmanIntegral (hκ : m + 2 ≤ κ) (hf : BergmanBound κ m C f) :
    DifferentiableOn ℂ (bergmanIntegral (2 * κ) f) {t | 0 < t.im} := by
  intro t₀ ht₀
  rw [Set.mem_ofPred_eq] at ht₀
  set n := 2 * κ with hn
  let F' : ℂ → ℍ → ℂ := fun t z ↦ f z * (-(n * (z.im : ℂ) ^ n) / (t - conj (z : ℂ)) ^ (n + 1))
  have hint : Integrable fun z ↦ f z * bergmanKernel n t₀ z :=
    integrable_bergman hκ hf ⟨t₀, ht₀⟩
  have hball : ∀ t ∈ Metric.ball t₀ (t₀.im / 2), t₀.im / 2 < t.im := by
    intro t ht
    have h1 : |t.im - t₀.im| < t₀.im / 2 := by
      rw [← sub_im]
      exact (Complex.abs_im_le_norm _).trans_lt (by rwa [← dist_eq_norm])
    linarith [(abs_lt.mp h1).1]
  have hdist : ∀ t ∈ Metric.ball t₀ (t₀.im / 2), ∀ z : ℍ,
      ‖t₀ - conj (z : ℂ)‖ / 2 ≤ ‖t - conj (z : ℂ)‖ ∧ t₀.im / 2 ≤ ‖t - conj (z : ℂ)‖ := by
    intro t ht z
    have h1 : t₀.im ≤ ‖t₀ - conj (z : ℂ)‖ := by
      refine le_trans ?_ (Complex.im_le_norm _)
      simp only [sub_im, conj_im, coe_im]
      linarith [z.im_pos]
    have h2 : ‖t₀ - conj (z : ℂ)‖ ≤ ‖t - conj (z : ℂ)‖ + ‖t₀ - t‖ := by
      have : t₀ - conj (z : ℂ) = (t - conj (z : ℂ)) + (t₀ - t) := by ring
      rw [this]; exact norm_add_le _ _
    have h3 : ‖t₀ - t‖ < t₀.im / 2 := by
      rwa [← dist_eq_norm, dist_comm]
    constructor
    · linarith
    · refine le_trans ?_ (Complex.im_le_norm _)
      simp only [sub_im, conj_im, coe_im]
      linarith [z.im_pos, hball t ht]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℍ))
    (F := fun t z ↦ f z * bergmanKernel n t z) (F' := F') (x₀ := t₀)
    (s := Metric.ball t₀ (t₀.im / 2))
    (bound := fun z ↦ (n * 2 ^ n * (2 / t₀.im)) * ‖f z * bergmanKernel n t₀ z‖)
    (Metric.ball_mem_nhds t₀ (by linarith))
    (Filter.Eventually.of_forall fun t ↦ hf.meas.mul (measurable_kernel n t).aestronglyMeasurable)
    hint (hf.meas.mul ?_) (Filter.Eventually.of_forall ?_) (hint.norm.const_mul _)
    (Filter.Eventually.of_forall ?_)
  · exact key.2.differentiableAt.differentiableWithinAt
  · have h1 : Measurable fun z : ℍ ↦ (z.im : ℂ) :=
      Complex.measurable_ofReal.comp UpperHalfPlane.continuous_im.measurable
    have h2 : Measurable fun z : ℍ ↦ conj (z : ℂ) :=
      Complex.continuous_conj.measurable.comp measurable_coe
    exact ((((h1.pow_const n).const_mul (n : ℂ)).neg).div
      ((measurable_const.sub h2).pow_const (n + 1))).aestronglyMeasurable
  · intro z t ht
    obtain ⟨h1, h2⟩ := hdist t ht z
    have h0 : 0 < ‖t₀ - conj (z : ℂ)‖ := norm_pos_iff.mpr (sub_conj_ne_zero ht₀ z)
    have h3 : 0 < t₀.im / 2 := by linarith
    have hz := z.im_pos
    simp only [F', norm_mul, bergmanKernel, norm_div, norm_neg, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hz.le]
    have h4 : (‖t₀ - conj (z : ℂ)‖ / 2) ^ n * (t₀.im / 2) ≤ ‖t - conj (z : ℂ)‖ ^ (n + 1) := by
      rw [pow_succ]
      gcongr
    calc ‖f z‖ * (n * z.im ^ n / ‖t - conj (z : ℂ)‖ ^ (n + 1))
        ≤ ‖f z‖ * (n * z.im ^ n / ((‖t₀ - conj (z : ℂ)‖ / 2) ^ n * (t₀.im / 2))) := by gcongr
      _ = _ := by
          rw [div_pow]
          field_simp
  · intro z t ht
    have h1 : t - conj (z : ℂ) ≠ 0 := sub_conj_ne_zero (by linarith [hball t ht]) z
    have h2 : HasDerivAt (fun t : ℂ ↦ (t - conj (z : ℂ)) ^ n)
        (n * (t - conj (z : ℂ)) ^ (n - 1) * 1) t :=
      ((hasDerivAt_id t).sub_const _).pow n
    have h3 := ((h2.inv (pow_ne_zero n h1)).const_mul ((z.im : ℂ) ^ n)).const_mul (f z)
    have h4 : (fun t ↦ f z * bergmanKernel n t z) =
        fun t ↦ f z * ((z.im : ℂ) ^ n * ((t - conj (z : ℂ)) ^ n)⁻¹) := by
      funext t
      rw [bergmanKernel, div_eq_mul_inv]
    rw [h4]
    refine h3.congr_deriv ?_
    change _ = f z * (-(n * (z.im : ℂ) ^ n) / (t - conj (z : ℂ)) ^ (n + 1))
    rw [mul_one]
    congr 1
    rcases Nat.eq_zero_or_pos n with h4 | h4
    · simp [h4]
    · obtain ⟨p, hp⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      rw [hp, Nat.add_sub_cancel]
      field_simp
      ring

/-! ### Equivariance -/

private lemma bergmanKernel_smul (n : ℕ) (g : SL(2, ℝ)) (t z : ℍ) :
    bergmanKernel n ((g • t : ℍ) : ℂ) (g • z) =
      (g 1 0 * t + g 1 1 : ℂ) ^ n * (((g 1 0 * z + g 1 1 : ℂ) ^ n)⁻¹ * bergmanKernel n t z) := by
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) this
  have hd : ∀ w : ℍ, (g 1 0 * w + g 1 1 : ℂ) ≠ 0 := fun w ↦ denom_ne_zero (g : GL (Fin 2) ℝ) w
  have hcoe : ∀ w : ℍ, ((g • w : ℍ) : ℂ) = (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) := fun w ↦ by
    rw [coe_specialLinearGroup_apply]; rfl
  have hd' : (g 1 0 * conj (z : ℂ) + g 1 1 : ℂ) ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).mpr (hd z)
    simpa using this
  have h1 : ((g • t : ℍ) : ℂ) - conj ((g • z : ℍ) : ℂ) =
      (t - conj (z : ℂ)) / ((g 1 0 * t + g 1 1) * (g 1 0 * conj (z : ℂ) + g 1 1)) := by
    rw [hcoe, hcoe, map_div₀]
    simp only [map_add, map_mul, conj_ofReal]
    rw [div_sub_div _ _ (hd t) hd']
    congr 1
    linear_combination ((t : ℂ) - conj (z : ℂ)) * hdet
  have h2 : ((g • z).im : ℂ) =
      z.im / ((g 1 0 * z + g 1 1) * (g 1 0 * conj (z : ℂ) + g 1 1)) := by
    have h3 : (g • z).im = z.im / Complex.normSq (g 1 0 * z + g 1 1) := by
      have := UpperHalfPlane.im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
      rw [show ((g : GL (Fin 2) ℝ).det.val) = 1 by simp, abs_one, one_mul] at this
      exact this
    rw [h3, ofReal_div, ← Complex.mul_conj]
    simp
  rw [bergmanKernel, bergmanKernel, h1, h2]
  simp only [div_pow, mul_pow]
  have h4 := pow_ne_zero n (hd t)
  have h5 := pow_ne_zero n (hd z)
  have h6 := pow_ne_zero n hd'
  rcases eq_or_ne ((t - conj (z : ℂ)) ^ n) 0 with h7 | h7
  · simp [h7]
  · field_simp

private lemma bergmanIntegral_smul (n : ℕ) (g : SL(2, ℝ)) (f : ℍ → ℂ) (t : ℍ) :
    bergmanIntegral n f ((g • t : ℍ) : ℂ) = (g 1 0 * t + g 1 1 : ℂ) ^ n *
      bergmanIntegral n (fun z ↦ ((g 1 0 * z + g 1 1 : ℂ) ^ n)⁻¹ * f (g • z)) t := by
  rw [bergmanIntegral, ← integral_comp_smul_SL g, bergmanIntegral, ← integral_const_mul]
  congr 1
  funext z
  rw [bergmanKernel_smul]
  ring

-- The Bergman integral of weight `n` commutes with the action of weight `n` of `z ↦ -1/z`.
lemma bergmanIntegral_S_smul (n : ℕ) (f : ℍ → ℂ) (t : ℍ) :
    bergmanIntegral n f ((S • t : ℍ) : ℂ) =
      (t : ℂ) ^ n * bergmanIntegral n (fun z ↦ ((z : ℂ) ^ n)⁻¹ * f (S • z)) t := by
  have h := bergmanIntegral_smul n (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) S) f t
  have h1 : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) S 1 0 = 1 := by simp [ModularGroup.S]
  have h2 : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) S 1 1 = 0 := by simp [ModularGroup.S]
  rw [h1, h2] at h
  simp only [ofReal_one, one_mul, ofReal_zero, add_zero] at h
  exact h

-- The Bergman integral commutes with the translation `z ↦ z + 1`.
lemma bergmanIntegral_T_smul (n : ℕ) (f : ℍ → ℂ) (t : ℍ) :
    bergmanIntegral n f ((T • t : ℍ) : ℂ) = bergmanIntegral n (fun z ↦ f (T • z)) t := by
  have h := bergmanIntegral_smul n (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) T) f t
  have h1 : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) T 1 0 = 0 := by simp [ModularGroup.T]
  have h2 : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) T 1 1 = 1 := by simp [ModularGroup.T]
  rw [h1, h2] at h
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, zero_add, one_pow, inv_one] at h
  exact h

/-! ### Holomorphic functions -/

private lemma denom_SL_ne_zero (g : SL(2, ℝ)) (z : ℍ) : (g 1 0 * z + g 1 1 : ℂ) ≠ 0 :=
  denom_ne_zero (g : GL (Fin 2) ℝ) z

private lemma im_smul_SL (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).im = z.im / ‖(g 1 0 * z + g 1 1 : ℂ)‖ ^ 2 := by
  have := UpperHalfPlane.im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
  rw [show ((g : GL (Fin 2) ℝ).det.val) = 1 by simp, abs_one, one_mul] at this
  rw [← Complex.normSq_eq_norm_sq]
  exact this

private lemma size_smul_SL_le (g : SL(2, ℝ)) (z : ℍ) :
    size (g • z) ≤ size z * size (g • UpperHalfPlane.I) := by
  refine (size_le_mul_size (g • z) (g • UpperHalfPlane.I)).trans (le_of_eq ?_)
  rw [dist_smul]; rfl

private lemma norm_slash_mul_im_pow (κ : ℕ) (g : SL(2, ℝ)) (f : ℍ → ℂ) (z : ℍ) :
    ‖((g 1 0 * z + g 1 1 : ℂ) ^ (2 * κ))⁻¹ * f (g • z)‖ * z.im ^ κ =
      ‖f (g • z)‖ * (g • z).im ^ κ := by
  have h := norm_pos_iff.mpr (denom_SL_ne_zero g z)
  rw [im_smul_SL, norm_mul, norm_inv, norm_pow, div_pow, ← pow_mul]
  field_simp

private lemma BergmanBound.slash (hf : BergmanBound κ m C f) (hc : Continuous f) (g : SL(2, ℝ)) :
    BergmanBound κ m (C * size (g • UpperHalfPlane.I) ^ m)
      (fun z ↦ ((g 1 0 * z + g 1 1 : ℂ) ^ (2 * κ))⁻¹ * f (g • z)) := by
  have hC := nonneg_of_bound hf
  constructor
  · apply Continuous.aestronglyMeasurable
    refine Continuous.mul (Continuous.inv₀ ?_ fun z ↦ pow_ne_zero _ (denom_SL_ne_zero g z)) ?_
    · fun_prop
    · exact hc.comp (continuous_const_smul g)
  · intro z
    rw [norm_slash_mul_im_pow]
    refine (hf.bound _).trans ?_
    rw [mul_assoc, ← mul_pow, mul_comm (size _)]
    gcongr
    · exact size_nonneg _
    · exact size_smul_SL_le g z

-- The rotation about `i` by the angle `θ`.
private noncomputable def rot (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)], by
    rw [Matrix.det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]⟩

private lemma rot_smul_I (θ : ℝ) : rot θ • UpperHalfPlane.I = UpperHalfPlane.I := by
  ext
  have h := denom_SL_ne_zero (rot θ) UpperHalfPlane.I
  rw [coe_specialLinearGroup_apply]
  change ((Real.cos (θ / 2) : ℝ) * Complex.I + (Real.sin (θ / 2) : ℝ)) /
    ((-Real.sin (θ / 2) : ℝ) * Complex.I + (Real.cos (θ / 2) : ℝ)) = Complex.I
  change ((-Real.sin (θ / 2) : ℝ) * Complex.I + (Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 at h
  rw [div_eq_iff h]
  push_cast
  linear_combination Complex.sin (θ / 2) * Complex.I_sq

private lemma continuous_rot : Continuous rot := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · change Continuous fun θ : ℝ ↦ Real.cos (θ / 2); fun_prop
  · change Continuous fun θ : ℝ ↦ Real.sin (θ / 2); fun_prop
  · change Continuous fun θ : ℝ ↦ -Real.sin (θ / 2); fun_prop
  · change Continuous fun θ : ℝ ↦ Real.cos (θ / 2); fun_prop

-- A function of `ζ` in the closed unit disc. Its value at the point `exp(i θ)` of the unit circle
-- is the slash of weight `n` of `f` by the rotation `rot θ`, evaluated at `z` and multiplied by the
-- `n`th power of the automorphy factor of `rot θ` at `i` (`discFn_circle`).
private noncomputable def discFn (n : ℕ) (f : ℍ → ℂ) (z : ℍ) (ζ : ℂ) : ℂ :=
  let w := ((z : ℂ) - I) / (z + I)
  ((1 - w) ^ n) * (((1 - w * ζ) ^ n)⁻¹ * f (ofComplex (I * (1 + w * ζ) / (1 - w * ζ))))

private lemma add_I_ne_zero (z : ℍ) : (z : ℂ) + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [add_im, coe_im, I_im, zero_im] at this
  linarith [z.im_pos]

private lemma norm_disc_lt (z : ℍ) : ‖((z : ℂ) - I) / (z + I)‖ < 1 := by
  have h := norm_pos_iff.mpr (add_I_ne_zero z)
  rw [norm_div, div_lt_one h]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [sub_re, coe_re, I_re, sub_zero, sub_im, coe_im, I_im, add_re, add_zero, add_im]
  nlinarith [z.im_pos]

private lemma one_sub_ne_zero {w ζ : ℂ} (hw : ‖w‖ < 1) (hζ : ‖ζ‖ ≤ 1) : 1 - w * ζ ≠ 0 := by
  intro h
  have h1 : w * ζ = 1 := by linear_combination -h
  have h2 : ‖w * ζ‖ < 1 := by
    rw [norm_mul]
    calc ‖w‖ * ‖ζ‖ ≤ ‖w‖ * 1 := by gcongr
      _ < 1 := by linarith
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

private lemma im_cayley_pos {w ζ : ℂ} (hw : ‖w‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    0 < (I * (1 + w * ζ) / (1 - w * ζ)).im := by
  have h0 := one_sub_ne_zero hw hζ
  have h2 : ‖w * ζ‖ < 1 := by
    rw [norm_mul]
    calc ‖w‖ * ‖ζ‖ ≤ ‖w‖ * 1 := by gcongr
      _ < 1 := by linarith
  set u := w * ζ with hu
  have h3 : (I * (1 + u) / (1 - u)).im = (1 - Complex.normSq u) / Complex.normSq (1 - u) := by
    rw [div_im]
    simp only [mul_re, mul_im, I_re, I_im, add_re, add_im, one_re, one_im, sub_re, sub_im,
      Complex.normSq_apply]
    ring
  rw [h3]
  apply div_pos _ (Complex.normSq_pos.mpr h0)
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg u]

private lemma differentiableAt_discFn {n : ℕ}
    (hhol : DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im}) (z : ℍ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    DifferentiableAt ℂ (discFn n f z) ζ := by
  have hw := norm_disc_lt z
  have h0 := one_sub_ne_zero hw hζ
  unfold discFn
  set w := ((z : ℂ) - I) / (z + I) with hwdef
  have h1 : DifferentiableAt ℂ (fun ζ : ℂ ↦ 1 - w * ζ) ζ := by fun_prop
  have h2 : DifferentiableAt ℂ (fun ζ : ℂ ↦ I * (1 + w * ζ) / (1 - w * ζ)) ζ :=
    DifferentiableAt.div (by fun_prop) h1 h0
  have h3 : DifferentiableAt ℂ (f ∘ ofComplex) (I * (1 + w * ζ) / (1 - w * ζ)) :=
    (hhol _ (im_cayley_pos hw hζ)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds (im_cayley_pos hw hζ))
  exact (((h1.pow n).inv (pow_ne_zero n h0)).mul (h3.comp ζ h2)).const_mul _

private lemma discFn_zero (n : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    discFn n f z 0 = (2 * I / (z + I)) ^ n * f UpperHalfPlane.I := by
  have h := add_I_ne_zero z
  have h1 : 1 - ((z : ℂ) - I) / (z + I) = 2 * I / (z + I) := by
    field_simp; ring
  simp only [discFn, mul_zero, add_zero, sub_zero, one_pow, inv_one, one_mul, mul_one, div_one, h1]
  congr 2
  exact ofComplex_apply UpperHalfPlane.I

private lemma discFn_circle (n : ℕ) (f : ℍ → ℂ) (z : ℍ) (θ : ℝ) :
    discFn n f z (circleMap 0 1 θ) =
      (rot θ 1 0 * Complex.I + rot θ 1 1 : ℂ) ^ n *
        (((rot θ 1 0 * z + rot θ 1 1 : ℂ) ^ n)⁻¹ * f (rot θ • z)) := by
  have hz := add_I_ne_zero z
  have hw := norm_disc_lt z
  have hd := denom_SL_ne_zero (rot θ) z
  set c : ℂ := Complex.cos (θ / 2) with hc
  set s : ℂ := Complex.sin (θ / 2) with hs
  have hcs : s ^ 2 + c ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  have hζ : circleMap 0 1 θ = (c + s * I) ^ 2 := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, hc, hs, ← Complex.exp_mul_I,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h10 : (rot θ 1 0 : ℂ) = -s := by simp [rot, hs]
  have h11 : (rot θ 1 1 : ℂ) = c := by simp [rot, hc]
  have h00 : (rot θ 0 0 : ℂ) = c := by simp [rot, hc]
  have h01 : (rot θ 0 1 : ℂ) = s := by simp [rot, hs]
  rw [h10, h11] at hd ⊢
  have hζ1 : ‖(c + s * I) ^ 2‖ ≤ 1 := by rw [← hζ]; simp [circleMap]
  have h0 := one_sub_ne_zero hw hζ1
  have hcs' : (c + s * I) * (c - s * I) = 1 := by linear_combination hcs - s ^ 2 * Complex.I_sq
  have hne : c - s * I ≠ 0 := right_ne_zero_of_mul_eq_one hcs'
  -- the two factors of automorphy agree
  have h1 : (-s * I + c) * (1 - ((z : ℂ) - I) / (z + I) * (c + s * I) ^ 2) =
      (1 - ((z : ℂ) - I) / (z + I)) * (-s * z + c) := by
    field_simp
    have h3 : (c - s * I) * (c + s * I) ^ 2 = c + s * I := by
      rw [sq, ← mul_assoc, mul_comm (c - s * I), hcs', one_mul]
    linear_combination -((z : ℂ) - I) * h3
  have h2 : I * (1 + ((z : ℂ) - I) / (z + I) * (c + s * I) ^ 2) /
      (1 - ((z : ℂ) - I) / (z + I) * (c + s * I) ^ 2) = ((rot θ • z : ℍ) : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    change _ = ((rot θ 0 0 : ℂ) * z + (rot θ 0 1 : ℂ)) / ((rot θ 1 0 : ℂ) * z + (rot θ 1 1 : ℂ))
    rw [h00, h01, h10, h11, div_eq_div_iff h0 hd]
    apply mul_left_cancel₀ hz
    have h3 : ((z : ℂ) + I) * (((z : ℂ) - I) / (z + I)) = z - I := by field_simp
    have h4 : (z + I) * (I * (1 + ((z : ℂ) - I) / (z + I) * (c + s * I) ^ 2) * (-s * z + c)) =
        I * ((z + I) + (z - I) * (c + s * I) ^ 2) * (-s * z + c) := by
      linear_combination I * (c + s * I) ^ 2 * (-s * z + c) * h3
    have h5 : (z + I) * ((c * z + s) * (1 - ((z : ℂ) - I) / (z + I) * (c + s * I) ^ 2)) =
        (c * z + s) * ((z + I) - (z - I) * (c + s * I) ^ 2) := by
      linear_combination -(c * z + s) * (c + s * I) ^ 2 * h3
    rw [h4, h5]
    have h6 : I * (-s * z + c) - (c * z + s) = -(c + s * I) * (z - I) := by
      linear_combination -s * Complex.I_sq
    have h7 : I * (-s * z + c) + (c * z + s) = (c - s * I) * (z + I) := by
      linear_combination s * Complex.I_sq
    have h8 : I * ((z + I) + (z - I) * (c + s * I) ^ 2) * (-s * z + c) -
        (c * z + s) * ((z + I) - (z - I) * (c + s * I) ^ 2) =
        (z + I) * (I * (-s * z + c) - (c * z + s)) +
          (z - I) * (c + s * I) ^ 2 * (I * (-s * z + c) + (c * z + s)) := by ring
    have h9 : (c + s * I) ^ 2 * (c - s * I) = c + s * I := by
      rw [sq, mul_assoc, hcs', mul_one]
    have h10' : I * ((z + I) + (z - I) * (c + s * I) ^ 2) * (-s * z + c) -
        (c * z + s) * ((z + I) - (z - I) * (c + s * I) ^ 2) = 0 := by
      rw [h8, h6, h7]
      linear_combination ((z : ℂ) - I) * (z + I) * h9
    linear_combination h10'
  simp only [discFn, hζ, h2]
  rw [ofComplex_apply, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero n h0) (pow_ne_zero n hd),
    ← mul_pow, ← mul_pow, h1]

-- For `κ ≥ m + 2`, the value at `i` of the Bergman integral of a holomorphic function `f` with
-- `BergmanBound κ m C f`.
private lemma bergmanIntegral_I (hκ : m + 2 ≤ κ) (hf : BergmanBound κ m C f)
    (hhol : DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im}) (hc : Continuous f) :
    bergmanIntegral (2 * κ) f I =
      bergmanIntegral (2 * κ) (fun z ↦ (2 * I / (z + I)) ^ (2 * κ)) I *
        f UpperHalfPlane.I := by
  set n := 2 * κ with hn
  set K : ℍ → ℂ := bergmanKernel n I with hK
  -- the slash of `f` by a rotation, normalised at `i`
  let G : ℝ → ℍ → ℂ := fun θ z ↦ discFn n f z (circleMap 0 1 θ)
  have hG : ∀ θ, bergmanIntegral n f I = ∫ z, G θ z * K z := by
    intro θ
    have h1 := bergmanIntegral_smul n (rot θ) f UpperHalfPlane.I
    rw [rot_smul_I, UpperHalfPlane.coe_I] at h1
    rw [h1, bergmanIntegral, ← integral_const_mul]
    congr 1
    funext z
    simp only [G, discFn_circle]
    ring
  have hsI : size UpperHalfPlane.I = 2 := by simp [size]
  have hu : ∀ θ, ‖(rot θ 1 0 * Complex.I + rot θ 1 1 : ℂ)‖ = 1 := by
    intro θ
    have h1 := im_smul_SL (rot θ) UpperHalfPlane.I
    rw [rot_smul_I] at h1
    have h2 : UpperHalfPlane.I.im = 1 := rfl
    rw [h2] at h1
    rw [UpperHalfPlane.coe_I] at h1
    have h4 : ‖(rot θ 1 0 * Complex.I + rot θ 1 1 : ℂ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (by
        have := denom_SL_ne_zero (rot θ) UpperHalfPlane.I
        rwa [UpperHalfPlane.coe_I] at this)
    have h5 : ‖(rot θ 1 0 * Complex.I + rot θ 1 1 : ℂ)‖ ^ 2 = 1 := by
      field_simp at h1
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h5
  have hGb : ∀ θ, BergmanBound κ m (C * 2 ^ m) (G θ) := by
    intro θ
    have h1 := hf.slash hc (rot θ)
    rw [rot_smul_I, hsI] at h1
    have h2 : G θ = fun z : ℍ ↦ (rot θ 1 0 * Complex.I + rot θ 1 1 : ℂ) ^ n *
        (((rot θ 1 0 * z + rot θ 1 1 : ℂ) ^ n)⁻¹ * f (rot θ • z)) := by
      funext z; exact discFn_circle n f z θ
    constructor
    · rw [h2]; exact h1.meas.const_mul _
    · intro z
      rw [h2]
      simp only
      rw [norm_mul, norm_pow, hu, one_pow, one_mul]
      exact h1.bound z
  have hKc : Continuous K := by
    rw [hK]
    unfold bergmanKernel
    refine Continuous.div (by fun_prop) (by fun_prop) fun z ↦ pow_ne_zero _ ?_
    exact sub_conj_ne_zero (by simp) z
  -- the integrand is integrable on the product
  have hint : Integrable (fun p : ℝ × ℍ ↦ G p.1 p.2 * K p.2)
      ((volume.restrict (Set.Ioc 0 (2 * π))).prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℍ ↦ (1 : ℝ) * (C * 2 ^ m * size UpperHalfPlane.I ^ m *
        ((2 * Real.cosh (dist UpperHalfPlane.I p.2)) ^ 2)⁻¹))
        ((volume.restrict (Set.Ioc 0 (2 * π))).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod
        ((integral_cosh_sq_inv UpperHalfPlane.I).1.const_mul
          (C * 2 ^ m * size UpperHalfPlane.I ^ m))
    refine h1.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · apply Continuous.aestronglyMeasurable
      have h2 : (fun p : ℝ × ℍ ↦ G p.1 p.2 * K p.2) = fun p : ℝ × ℍ ↦
          (rot p.1 1 0 * Complex.I + rot p.1 1 1 : ℂ) ^ n *
          (((rot p.1 1 0 * p.2 + rot p.1 1 1 : ℂ) ^ n)⁻¹ * f (rot p.1 • p.2)) * K p.2 := by
        funext p; simp only [G, discFn_circle]
      rw [h2]
      have h3 : ∀ i j, Continuous fun p : ℝ × ℍ ↦ (rot p.1 i j : ℂ) := fun i j ↦
        Complex.continuous_ofReal.comp
          (((continuous_subtype_val.comp continuous_rot).matrix_elem i j).comp continuous_fst)
      have h4 : Continuous fun p : ℝ × ℍ ↦ (p.2 : ℂ) := continuous_coe.comp continuous_snd
      have h5 : Continuous fun p : ℝ × ℍ ↦ rot p.1 • p.2 :=
        (continuous_rot.comp continuous_fst).smul continuous_snd
      exact ((((h3 1 0).mul continuous_const).add (h3 1 1)).pow n).mul
        (((((h3 1 0).mul h4).add (h3 1 1)).pow n).inv₀
          (fun p ↦ pow_ne_zero n (denom_SL_ne_zero (rot p.1) p.2)) |>.mul (hc.comp h5)) |>.mul
          (hKc.comp continuous_snd)
    · have h2 := norm_integrand_le hκ (hGb p.1) UpperHalfPlane.I p.2
      rw [show UpperHalfPlane.I.im = 1 from rfl, one_pow, mul_one] at h2
      rw [UpperHalfPlane.coe_I] at h2
      rw [one_mul]
      exact h2
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hpi' : (2 * π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  -- average over the rotations
  have h1 : ∫ θ in (0 : ℝ)..2 * π, ∫ z, G θ z * K z =
      ∫ z, ∫ θ in (0 : ℝ)..2 * π, G θ z * K z := by
    simp only [intervalIntegral.integral_of_le hpi.le]
    exact integral_integral_swap hint
  have h2 : ∀ z, ∫ θ in (0 : ℝ)..2 * π, G θ z * K z =
      (2 * π) * ((2 * I / (z + I)) ^ n * f UpperHalfPlane.I * K z) := by
    intro z
    rw [intervalIntegral.integral_mul_const]
    have h3 : Real.circleAverage (discFn n f z) 0 1 = discFn n f z 0 := by
      apply DiffContOnCl.circleAverage
      apply DifferentiableOn.diffContOnCl
      intro ζ hζ
      rw [abs_one, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hζ
      exact (differentiableAt_discFn hhol z hζ).differentiableWithinAt
    rw [Real.circleAverage_def, discFn_zero] at h3
    have h4 : ∫ θ in (0 : ℝ)..2 * π, G θ z =
        (2 * π) * ((2 * I / (z + I)) ^ n * f UpperHalfPlane.I) := by
      rw [← h3, Complex.real_smul]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ hpi', one_mul]
    rw [h4]; ring
  simp only [← hG, h2] at h1
  rw [intervalIntegral.integral_const, integral_const_mul, sub_zero, Complex.real_smul] at h1
  push_cast at h1
  have h3 := mul_left_cancel₀ hpi' h1
  rw [h3, bergmanIntegral, ← integral_mul_const]
  congr 1
  funext z
  ring

-- For `κ ≥ m + 2`, the Bergman integral of weight `2 κ` multiplies the holomorphic functions `f`
-- with `BergmanBound κ m C f` by the constant `bergmanConst κ`.
theorem bergmanIntegral_of_holomorphic (hκ : m + 2 ≤ κ) (hf : BergmanBound κ m C f)
    (hhol : DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im}) (t : ℍ) :
    bergmanIntegral (2 * κ) f t = bergmanConst κ * f t := by
  have hc : Continuous f := by
    have h1 : f = fun z : ℍ ↦ (f ∘ ofComplex) (z : ℂ) := by
      funext z; exact (comp_ofComplex f z).symm
    rw [h1]
    exact hhol.continuousOn.comp_continuous continuous_coe fun z ↦ z.im_pos
  set g := t.toSL2R with hg
  have hgI : g • UpperHalfPlane.I = t := toSL2R_smul_I t
  have hy := Real.sqrt_pos.mpr t.im_pos
  have h10 : (g 1 0 : ℝ) = 0 := by
    change (t.toSL2R : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _
    rw [coe_toSL2R]; simp
  have h11 : (g 1 1 : ℝ) = 1 / √t.im := by
    change (t.toSL2R : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _
    rw [coe_toSL2R]; simp
  have h00 : (g 0 0 : ℝ) = √t.im := by
    change (t.toSL2R : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _
    rw [coe_toSL2R]; simp
  have h01 : (g 0 1 : ℝ) = t.re / √t.im := by
    change (t.toSL2R : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _
    rw [coe_toSL2R]; simp
  have hcoe : ∀ z : ℍ, ((g • z : ℍ) : ℂ) = t.im * z + t.re := by
    intro z
    rw [coe_specialLinearGroup_apply]
    change ((g 0 0 : ℝ) * (z : ℂ) + (g 0 1 : ℝ)) / ((g 1 0 : ℝ) * (z : ℂ) + (g 1 1 : ℝ)) = _
    rw [h00, h01, h10, h11]
    have h1 : ((√t.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have h2 : ((√t.im : ℝ) : ℂ) ^ 2 = t.im := by
      exact_mod_cast congrArg ((↑) : ℝ → ℂ) (Real.sq_sqrt t.im_pos.le)
    push_cast
    rw [zero_mul, zero_add, ← h2]
    field_simp
  have h1 := bergmanIntegral_smul (2 * κ) g f UpperHalfPlane.I
  have h2 := bergmanIntegral_I hκ (hf.slash hc g) (by
    have h3 : DifferentiableOn ℂ (fun w : ℂ ↦ (((g 1 1 : ℝ) : ℂ) ^ (2 * κ))⁻¹ *
        (f ∘ ofComplex) (t.im * w + t.re)) {z | 0 < z.im} := by
      refine DifferentiableOn.const_mul ?_ _
      refine hhol.comp (by fun_prop) fun w hw ↦ ?_
      rw [Set.mem_ofPred_eq] at hw ⊢
      simpa using mul_pos t.im_pos hw
    refine h3.congr fun w hw ↦ ?_
    rw [Set.mem_ofPred_eq] at hw
    simp only [Function.comp_apply]
    rw [h10, ofReal_zero, zero_mul, zero_add]
    congr 2
    ext1
    have h4 : 0 < ((t.im : ℂ) * w + t.re).im := by simpa using mul_pos t.im_pos hw
    rw [hcoe, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos h4]) (by
      refine Continuous.mul (Continuous.inv₀ ?_ fun z ↦ pow_ne_zero _ (denom_SL_ne_zero g z)) ?_
      · fun_prop
      · exact hc.comp (continuous_const_smul g))
  rw [hgI, UpperHalfPlane.coe_I] at h1
  rw [hgI, UpperHalfPlane.coe_I] at h2
  have h5 : (g 1 0 * I + g 1 1 : ℂ) ^ (2 * κ) ≠ 0 := by
    have := pow_ne_zero (2 * κ) (denom_SL_ne_zero g UpperHalfPlane.I)
    rwa [UpperHalfPlane.coe_I] at this
  rw [h1, h2, bergmanConst]
  field_simp

private lemma bergmanBound_const (κ : ℕ) :
    BergmanBound κ 0 1 (fun z ↦ (2 * I / (z + I)) ^ (2 * κ)) := by
  constructor
  · apply Continuous.aestronglyMeasurable
    exact (Continuous.div continuous_const (continuous_coe.add continuous_const)
      add_I_ne_zero).pow _
  · intro z
    have h := norm_pos_iff.mpr (add_I_ne_zero z)
    have hz := z.im_pos
    rw [pow_zero, mul_one, pow_mul, norm_pow, ← mul_pow]
    apply pow_le_one₀ (by positivity)
    rw [norm_pow, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, div_pow,
      div_mul_eq_mul_div, div_le_one (by positivity), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [add_re, coe_re, I_re, add_zero, add_im, coe_im, I_im]
    nlinarith [sq_nonneg (z.im - 1), sq_nonneg z.re]

-- The constant `bergmanConst κ` is not zero if `κ ≥ 2`.
lemma bergmanConst_ne_zero (hκ : 2 ≤ κ) : bergmanConst κ ≠ 0 := by
  have hint := integrable_bergman (by simpa using hκ) (bergmanBound_const κ) UpperHalfPlane.I
  rw [UpperHalfPlane.coe_I] at hint
  let r : ℍ → ℝ := fun z ↦ ((z.im / Complex.normSq (z + I)) ^ 2) ^ κ
  have hr : ∀ z : ℍ, (2 * I / (z + I)) ^ (2 * κ) * bergmanKernel (2 * κ) I z =
      (-4) ^ κ * (r z : ℂ) := by
    intro z
    have h := add_I_ne_zero z
    have h1 : I - conj (z : ℂ) ≠ 0 := sub_conj_ne_zero (by simp) z
    have h2 : ((z : ℂ) + I) * (I - conj (z : ℂ)) = -(Complex.normSq (z + I) : ℂ) := by
      rw [← Complex.mul_conj]
      simp only [map_add, conj_I]
      ring
    have h3 : (Complex.normSq ((z : ℂ) + I) : ℂ) ≠ 0 := by
      exact_mod_cast (Complex.normSq_pos.mpr h).ne'
    simp only [bergmanKernel, r, pow_mul]
    rw [← div_pow, ← mul_pow]
    push_cast
    rw [← mul_pow]
    congr 1
    have h4 : (2 * I / ((z : ℂ) + I)) ^ 2 * ((z.im : ℂ) ^ 2 / (I - conj (z : ℂ)) ^ 2) =
        (2 * I) ^ 2 * (z.im : ℂ) ^ 2 / (((z : ℂ) + I) * (I - conj (z : ℂ))) ^ 2 := by
      field_simp
    rw [h4, h2, neg_sq, mul_pow, Complex.I_sq]
    field_simp
    ring
  have hrpos : ∀ z, 0 < r z := fun z ↦
    pow_pos (pow_pos (div_pos z.im_pos (Complex.normSq_pos.mpr (add_I_ne_zero z))) 2) κ
  have hrint : Integrable r := by
    have h1 : Integrable fun z : ℍ ↦ ((-4 : ℂ) ^ κ)⁻¹ *
        ((2 * I / (z + I)) ^ (2 * κ) * bergmanKernel (2 * κ) I z) := hint.const_mul _
    have h2 : (fun z : ℍ ↦ ((-4 : ℂ) ^ κ)⁻¹ *
        ((2 * I / (z + I)) ^ (2 * κ) * bergmanKernel (2 * κ) I z)) = fun z ↦ (r z : ℂ) := by
      funext z
      rw [hr, inv_mul_cancel_left₀ (pow_ne_zero κ (by norm_num))]
    rw [h2] at h1
    exact_mod_cast h1.re
  have hpos : 0 < ∫ z, r z := by
    rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hrpos z).le) hrint]
    have h1 : Function.support r = Set.univ := by
      ext z; simp [(hrpos z).ne']
    rw [h1]
    exact (pos_iff_ne_zero.mpr volume_fd_ne_zero).trans_le (measure_mono (Set.subset_univ _))
  rw [bergmanConst, bergmanIntegral]
  simp only [hr]
  rw [integral_const_mul, integral_complex_ofReal]
  exact mul_ne_zero (pow_ne_zero κ (by norm_num)) (by exact_mod_cast hpos.ne')

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
