/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.Decomposition
public import MathlibExt.Analysis.CKMRVInterpolation.Internal.RadialProfile
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.GaussianSuperposition

/-!
# Samples of Schwartz functions and of Gaussians

The samples of a Schwartz function are its values, those of its Fourier transform, and the radial
derivatives of both at the radii `√(2n)`, `n ≥ n₀`. In dimension `2 k`, where `(k, n₀)` is `(4, 1)`
or `(12, 2)`, the samples of a linear combination of Gaussians control all its Schwartz seminorms.
-/

open UpperHalfPlane ModularGroup Filter Topology
open MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
open scoped Real SchwartzMap FourierTransform LineDeriv ContDiff Nat

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

@[expose] public section

-- The combination of the functions `gs k z j` with the coefficients of a linear combination of
-- Gaussians. For `4 ∣ k`, these are its samples along a unit vector in dimension `2 k`
-- (`samp_gsum`).
noncomputable def smp (k : ℕ) {n₀ : ℕ} (c : ℍ →₀ ℂ) (j : Set.Ici n₀ × Fin 4) : ℂ :=
  c.sum fun z a ↦ a * gs k z j

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

-- The four maps on Schwartz functions whose values are sampled: the identity, the Fourier
-- transform, and each of the two followed by the derivative in the direction `e`.
noncomputable def smpMap (e : V) : Fin 4 → 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  ![ContinuousLinearMap.id ℂ _, FourierTransform.fourierCLM ℂ _, LineDeriv.lineDerivOpCLM ℂ _ e,
    LineDeriv.lineDerivOpCLM ℂ _ e ∘L FourierTransform.fourierCLM ℂ _]

-- The samples of a Schwartz function `f`: the values at `√(2n) e` of the four functions
-- `smpMap e i f`.
noncomputable def samp {n₀ : ℕ} (e : V) (f : 𝓢(V, ℂ)) (j : Set.Ici n₀ × Fin 4) : ℂ :=
  smpMap e j.2 f (√(2 * (j.1 : ℕ)) • e)

end

public section

/-! ### Estimates for Gaussian sums -/

section Estimates

variable {k n₀ : ℕ}

-- The series with terms `(n + 1)⁻²` over the index set of the samples converges.
lemma summable_index (n₀ : ℕ) :
    Summable fun j : Set.Ici n₀ × Fin 4 ↦ ((((j.1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
  have h1 : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
    have h2 := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine h2.congr fun n ↦ ?_
    push_cast
    rw [one_div]
  have h2 := (h1.comp_injective (Subtype.val_injective (p := (· ∈ Set.Ici n₀)))).mul_of_nonneg
    (g := fun _ : Fin 4 ↦ (1 : ℝ)) (hasSum_fintype _).summable (fun n ↦ by
      simp only [Function.comp_apply, Pi.zero_apply]; positivity) fun _ ↦ zero_le_one
  simpa using h2

private lemma one_add_pow_mul_exp_le (m : ℕ) (z : ℍ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ m * Real.exp (-(π * z.im * t)) ≤ m ! * Real.exp 1 * size z ^ m := by
  have hs := size_pos z
  have hy := z.im_pos
  have h1 : 1 + t ≤ size z * (1 + π * z.im * t) := by
    have h2 := one_le_size z
    have h3 : 1 ≤ size z * z.im := by
      have := inv_im_le_size z
      rwa [inv_le_iff_one_le_mul₀ hy] at this
    have h4 : t ≤ size z * z.im * t := le_mul_of_one_le_left ht h3
    have h5 : 0 ≤ size z * z.im * t := by positivity
    nlinarith [Real.pi_gt_three]
  have h2 := Real.pow_div_factorial_le_exp (1 + π * z.im * t) (by positivity) m
  rw [div_le_iff₀ (by positivity)] at h2
  calc _ ≤ (size z * (1 + π * z.im * t)) ^ m * Real.exp (-(π * z.im * t)) := by gcongr
    _ ≤ size z ^ m * (Real.exp (1 + π * z.im * t) * m !) * Real.exp (-(π * z.im * t)) := by
        rw [mul_pow]; gcongr
    _ = m ! * (Real.exp (1 + π * z.im * t) * Real.exp (-(π * z.im * t))) * size z ^ m := by ring
    _ = _ := by rw [← Real.exp_add]; congr 3; ring

-- For `(k, n₀)` equal to `(4, 1)` or `(12, 2)`, the numbers `smp k c j`, with a polynomial weight,
-- bound the derivatives of the profile of the Gaussian sum, with a polynomial weight.
private lemma exists_prof_le (hk : IsPair k n₀) (b m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ (c : ℍ →₀ ℂ) (B : ℝ),
      (∀ j : Set.Ici n₀ × Fin 4, (((j.1 : ℕ) : ℝ) + 1) ^ M * ‖smp k c j‖ ≤ B) →
      ∀ i ≤ b, ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m * ‖prof c i t‖ ≤ C * B := by
  -- the family of functions of the variable in the upper half-plane
  let G : Set.Ici (0 : ℝ) × Fin (b + 1) → ℍ → ℂ := fun p z ↦
    ((1 + p.1 : ℝ) ^ m : ℝ) *
      ((π * Complex.I * z) ^ (p.2 : ℕ) * Complex.exp (π * Complex.I * z * (p.1 : ℝ)))
  have hGh : ∀ p, Hol (G p) := fun p ↦
    Hol.of_eq (F := fun w ↦ ((1 + p.1 : ℝ) ^ m : ℝ) *
      ((π * Complex.I * w) ^ (p.2 : ℕ) * Complex.exp (π * Complex.I * w * (p.1 : ℝ))))
      (by fun_prop) fun _ ↦ rfl
  have hGU : UMod G := by
    refine ⟨m ! * Real.exp 1 * 4 ^ b, m + b, fun p z ↦ ?_⟩
    have hp : (0 : ℝ) ≤ p.1 := p.1.2
    have hpb : (p.2 : ℕ) ≤ b := Nat.lt_succ_iff.mp p.2.2
    have hs1 := one_le_size z
    have h1 : ‖(π * Complex.I * z : ℂ)‖ ≤ 4 * size z := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have := norm_le_size z
      have := Real.pi_lt_four
      gcongr
    have h2 : ‖(π * Complex.I * z : ℂ)‖ ^ (p.2 : ℕ) ≤ (4 * size z) ^ b :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans (pow_le_pow_right₀ (by linarith) hpb)
    have h3 := one_add_pow_mul_exp_le m z hp
    have hp1 : (0 : ℝ) ≤ (1 + p.1) ^ m := by positivity
    calc ‖G p z‖ = ‖(π * Complex.I * z : ℂ)‖ ^ (p.2 : ℕ) *
          ((1 + p.1) ^ m * Real.exp (-(π * z.im * p.1))) := by
          simp only [G]
          rw [norm_mul, norm_mul, norm_pow, mul_right_comm _ (z : ℂ), norm_cexp_pi_I,
            Complex.norm_real, Real.norm_of_nonneg hp1, coe_im, mul_right_comm π]
          ring
      _ ≤ (4 * size z) ^ b * (m ! * Real.exp 1 * size z ^ m) := by
          have := size_nonneg z
          gcongr
      _ = _ := by rw [mul_pow, pow_add]; ring
  obtain ⟨C, hC, M, α, hα, hsum⟩ := exists_interpolation hk hGh hGU
  set S := ∑' j : Set.Ici n₀ × Fin 4, ((((j.1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun j ↦ by positivity
  refine ⟨C * S, by positivity, M + 2, fun c B hB i hi t ht ↦ ?_⟩
  set p : Set.Ici (0 : ℝ) × Fin (b + 1) := (⟨t, ht⟩, ⟨i, Nat.lt_succ_iff.mpr hi⟩) with hp
  have h1 : HasSum (fun j ↦ α p j * smp k c j) (((1 + t : ℝ) ^ m : ℝ) * prof c i t) := by
    have h2 := hasSum_sum (s := c.support) fun z _ ↦ (hsum p z).mul_left (c z)
    have h3 : ∑ z ∈ c.support, c z * G p z = ((1 + t : ℝ) ^ m : ℝ) * prof c i t := by
      rw [prof, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [G, hp]; ring
    rw [h3] at h2
    refine h2.congr_fun fun j ↦ ?_
    rw [smp, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    ring
  have h2 : ‖(((1 + t : ℝ) ^ m : ℝ) : ℂ) * prof c i t‖ = (1 + t) ^ m * ‖prof c i t‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← h2, ← h1.tsum_eq]
  have h3 := ((summable_index n₀).hasSum).mul_left (C * B)
  refine (tsum_of_norm_bounded h3 fun j ↦ ?_).trans (le_of_eq (by rw [hS]; ring))
  have h4 : 0 < (((j.1 : ℕ) : ℝ) + 1) := by positivity
  rw [norm_mul]
  calc _ ≤ (C * (((j.1 : ℕ) : ℝ) + 1) ^ M) * ‖smp k c j‖ := by gcongr; exact hα p j
    _ = C * ((((j.1 : ℕ) : ℝ) + 1) ^ (M + 2) * ‖smp k c j‖) * ((((j.1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
        rw [pow_add]; field_simp
    _ ≤ _ := by
        gcongr
        exact hB j

-- For `(k, n₀)` equal to `(4, 1)` or `(12, 2)`, the numbers `smp k c j`, with a polynomial weight,
-- bound the Schwartz seminorms of the Gaussian sum. In dimension `2 k` they are its samples along a
-- unit vector (`samp_gsum`).
lemma exists_seminorm_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hk : IsPair k n₀) (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ (c : ℍ →₀ ℂ) (B : ℝ),
      (∀ j : Set.Ici n₀ × Fin 4, (((j.1 : ℕ) : ℝ) + 1) ^ M * ‖smp k c j‖ ≤ B) →
      SchwartzMap.seminorm ℝ a b (gsum V c) ≤ C * B := by
  obtain ⟨C, hC, m, h⟩ := exists_seminorm_gsum_le V a b
  obtain ⟨C', hC', M, h'⟩ := exists_prof_le hk b m
  exact ⟨C * C', by positivity, M, fun c B hB ↦ (h c _ (h' c B hB)).trans (by rw [mul_assoc])⟩

end Estimates

/-! ### The samples of a Gaussian sum -/

section Samples

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k n₀ : ℕ}

private lemma fourier_gsum_single (hV : Module.finrank ℝ V = 2 * k) (hk : 4 ∣ k) (z : ℍ) :
    𝓕 (gsum V (Finsupp.single z 1)) = ((z : ℂ) ^ k)⁻¹ • gsum V (Finsupp.single (S • z) 1) := by
  ext ξ
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb : 0 < (-(π * Complex.I * z) : ℂ).re := by simpa using mul_pos Real.pi_pos z.im_pos
  have h1 := fourier_gaussian_innerProductSpace hb ξ
  have h2 : ((2 * k : ℕ) / 2 : ℂ) = (k : ℕ) := by push_cast; ring
  rw [hV, h2, Complex.cpow_natCast] at h1
  have h3 : (gsum V (Finsupp.single z 1) : V → ℂ) =
      fun v ↦ Complex.exp (-(-(π * Complex.I * z)) * ‖v‖ ^ 2) := by
    funext v
    rw [gsum_apply, prof_single, one_mul, pow_zero, one_mul, neg_neg]
    push_cast; rfl
  rw [SchwartzMap.fourier_coe, h3, h1, smul_apply, gsum_apply, prof_single, one_mul,
    pow_zero, one_mul, smul_eq_mul, coe_S_smul]
  have h4 : ((π : ℂ) / -(π * Complex.I * z)) ^ k = ((z : ℂ) ^ k)⁻¹ := by
    have h5 : ((π : ℂ) / -(π * Complex.I * z)) = Complex.I * (z : ℂ)⁻¹ := by
      field_simp
      rw [Complex.I_sq]
    obtain ⟨l, rfl⟩ := hk
    rw [h5, mul_pow, pow_mul Complex.I, Complex.I_pow_four, one_pow, one_mul, inv_pow]
  rw [h4]
  congr 2
  field_simp
  push_cast
  linear_combination ((‖ξ‖ : ℂ) ^ 2) * Complex.I_sq

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma norm_sqrt_smul_sq {e : V} (he : ‖e‖ = 1) (n : ℕ) :
    ‖√(2 * (n : ℝ)) • e‖ ^ 2 = 2 * n := by
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma gsum_single_apply {e : V} (he : ‖e‖ = 1) (z : ℍ) (n : ℕ) :
    gsum V (Finsupp.single z 1) (√(2 * (n : ℝ)) • e) = qq z ^ n := by
  rw [gsum_apply, prof_single, norm_sqrt_smul_sq he, qq_eq, ← Complex.exp_nat_mul, one_mul,
    pow_zero, one_mul]
  congr 1
  push_cast; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma lineDeriv_gsum_single_apply {e : V} (he : ‖e‖ = 1) (z : ℍ) (n : ℕ) :
    (∂_{e} (gsum V (Finsupp.single z 1)) : 𝓢(V, ℂ)) (√(2 * (n : ℝ)) • e) =
      2 * π * Complex.I * √(2 * (n : ℝ)) * z * qq z ^ n := by
  set r := √(2 * (n : ℝ)) with hr
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h1 : HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2) (2 • (innerSL ℝ) (r • e)) (r • e) :=
    (hasStrictFDerivAt_norm_sq (r • e)).hasFDerivAt
  have h2 := (hasDerivAt_prof (Finsupp.single z 1) 0 (‖r • e‖ ^ 2)).hasFDerivAt.comp (r • e) h1
  have h0 : ⇑(gsum V (Finsupp.single z 1)) = prof (Finsupp.single z 1) 0 ∘ fun x ↦ ‖x‖ ^ 2 :=
    funext (gsum_apply V _)
  rw [← h0] at h2
  have h4 : prof (Finsupp.single z 1) (0 + 1) (‖r • e‖ ^ 2) =
      π * Complex.I * z * gsum V (Finsupp.single z 1) (r • e) := by
    rw [gsum_apply, prof_single, prof_single]; ring
  have h5 : (2 • (innerSL ℝ) (r • e)) e = 2 * r := by
    simp [he]
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, h5, h4,
    gsum_single_apply he, Complex.real_smul]
  push_cast; ring

private lemma samp_gsum_single (hV : Module.finrank ℝ V = 2 * k) (hk : 4 ∣ k) {e : V} (he : ‖e‖ = 1)
    (z : ℍ) (j : Set.Ici n₀ × Fin 4) : samp e (gsum V (Finsupp.single z 1)) j = gs k z j := by
  obtain ⟨n, i⟩ := j
  have hF : FourierTransform.fourierCLM ℂ 𝓢(V, ℂ) (gsum V (Finsupp.single z 1)) =
      ((z : ℂ) ^ k)⁻¹ • gsum V (Finsupp.single (S • z) 1) := fourier_gsum_single hV hk z
  fin_cases i
  · exact gsum_single_apply he z n
  · change FourierTransform.fourierCLM ℂ 𝓢(V, ℂ) (gsum V (Finsupp.single z 1)) _ = _
    rw [hF, smul_apply, gsum_single_apply he]; rfl
  · exact lineDeriv_gsum_single_apply he z n
  · change LineDeriv.lineDerivOpCLM ℂ 𝓢(V, ℂ) e
      (FourierTransform.fourierCLM ℂ 𝓢(V, ℂ) (gsum V (Finsupp.single z 1))) _ = _
    rw [hF, (LineDeriv.lineDerivOpCLM ℂ 𝓢(V, ℂ) e).map_smul, smul_apply,
      LineDeriv.lineDerivOpCLM_apply, lineDeriv_gsum_single_apply he]
    rfl

-- For `4 ∣ k`, the samples along a unit vector `e` of a linear combination of Gaussians in
-- dimension `2 k` are its combination of the functions `gs k z j`.
lemma samp_gsum (hV : Module.finrank ℝ V = 2 * k) (hk : 4 ∣ k) {e : V} (he : ‖e‖ = 1)
    (c : ℍ →₀ ℂ) (j : Set.Ici n₀ × Fin 4) : samp e (gsum V c) j = smp k c j := by
  rw [gsum_eq_sum, smp, Finsupp.sum, samp, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [(smpMap e j.2).map_smul, smul_apply, smul_eq_mul, ← samp_gsum_single hV hk he]
  rfl

/-! ### Decay of the samples -/

-- For `n₀ ≥ 1`, the samples along a unit vector `e` with index `n`, times `(n + 1) ^ M`, are
-- bounded by Schwartz seminorms of the four sampled functions.
lemma samp_le (hn₀ : 1 ≤ n₀) {e : V} (he : ‖e‖ = 1) (M : ℕ) (f : 𝓢(V, ℂ))
    (j : Set.Ici n₀ × Fin 4) : (((j.1 : ℕ) : ℝ) + 1) ^ M * ‖samp e f j‖ ≤
      SchwartzMap.seminorm ℝ (2 * M) 0 (smpMap e j.2 f) := by
  have h1 := SchwartzMap.norm_pow_mul_le_seminorm ℝ (smpMap e j.2 f) (2 * M)
    (√(2 * ((j.1 : ℕ) : ℝ)) • e)
  rw [pow_mul, norm_sqrt_smul_sq he] at h1
  refine le_trans ?_ h1
  have h2 : (1 : ℝ) ≤ (j.1 : ℕ) := by exact_mod_cast hn₀.trans j.1.2
  have h3 : ((j.1 : ℕ) : ℝ) + 1 ≤ 2 * (j.1 : ℕ) := by linarith
  rw [samp]
  gcongr

-- The samples of a difference are the differences of the samples.
lemma samp_sub (e : V) (f g : 𝓢(V, ℂ)) (j : Set.Ici n₀ × Fin 4) :
    samp e (f - g) j = samp e f j - samp e g j := by
  rw [samp, map_sub, sub_apply]; rfl

-- The Schwartz seminorms of the four sampled functions depend continuously on the function.
lemma continuous_seminorm_smpMap (e : V) (i : Fin 4) (a b : ℕ) :
    Continuous fun f : 𝓢(V, ℂ) ↦ SchwartzMap.seminorm ℝ a b (smpMap e i f) :=
  ((schwartz_withSeminorms ℝ V ℂ).continuous_seminorm (a, b)).comp (smpMap e i).continuous

end Samples

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
