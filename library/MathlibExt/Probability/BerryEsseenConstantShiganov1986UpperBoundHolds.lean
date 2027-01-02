/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstant
public import MathlibExt.Probability.BerryEsseenLeftCDF
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.CentralLimitTheorem

/-!
# Shiganov's upper bound for the Berry--Esseen constant

This file proves that the least common coefficient `BerryEsseenConstant.value` of the i.i.d.
Berry--Esseen inequality is at most `0.7655`.

Let `ν` be the law of the normalized sum of `n` independent copies of a standardized law with
third absolute moment `β`, and put `l = β / √n`. The proof bounds the distance between the
distribution functions of `ν` and of the standard normal law by `0.7655 * l`, in three steps.

* A smoothing inequality, built from the normalized half-line majorant `(1 + bOdd + bEven) / 2`
  whose excess `bExc` over the half-line indicator is integrable (`integrable_bExc`,
  `integral_bExc`), bounds the distance
  by `√(2 * π) / (2 * T)` plus a weighted integral over `(0, 1)` of the distance between the
  characteristic functions at `T * t`, for every `T > 0`.
* Taylor estimates of the characteristic function of the standardized law bound the distance
  between the characteristic functions of `ν` and of the standard normal law.
* The resulting integral is bounded separately on three ranges. For `l ≤ 0.15`, with
  `T = 9 / (4 * l)`, it is dominated by Gaussian moments and an exponentially small constant. For
  `0.15 ≤ l ≤ 0.71`, with `T = 14 / (5 * l)`, it is dominated by a step function whose sum is
  bounded in natural-number fixed-point arithmetic and checked by the kernel. For `l ≥ 0.71`, the
  one-sided Chebyshev inequality gives the distance bound `0.5435`, which suffices without
  smoothing.

## Main definitions

* `BerryEsseenWanted.shiganov1986UpperBound`: the proposition that `BerryEsseenConstant.value` is
  at most `7655 / 10000`.

## Main results

* `BerryEsseenWanted.shiganov1986UpperBound_holds`: this proposition holds.

Source: proof derived here for the bound stated in
`WantedExt.Probability.BerryEsseenConstantWanted`
(catalogue C19a, Shi1986 upper row (not read; unverified)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant

namespace BerryEsseenWanted

section CharFun

open Complex in
private lemma hasDerivAt_cis (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ cexp (r * I)) (cexp (s * I) * I) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
  simpa using (h1.mul_const I).cexp

private lemma exp_neg_le_quadratic {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-v) ≤ 1 - v + v ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hv
  have h1 : 0 < 1 + v + v ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h1 h).trans ?_
  rw [inv_le_iff_one_le_mul₀ h1]
  nlinarith [sq_nonneg (v ^ 2)]

open Complex in
private lemma norm_cis_sub_linear_le {x : ℝ} (hx : 0 ≤ x) :
    ‖cexp (x * I) - 1 - x * I‖ ≤ x ^ 2 / 2 := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
    (f := fun s : ℝ ↦ cexp (s * I) - 1 - s * I) (f' := fun s : ℝ ↦ cexp (s * I) * I - I)
    (B := fun s ↦ s ^ 2 / 2) (B' := fun s ↦ s) (by fun_prop) (fun s _ ↦ ?_) (by simp)
    (fun s ↦ ?_) (fun s hs ↦ ?_) (Set.right_mem_Icc.2 hx)
  · have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * I) I s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const I
    exact (((hasDerivAt_cis s).sub_const 1).sub h1).hasDerivWithinAt
  · simpa using ((hasDerivAt_pow 2 s).div_const 2)
  · have h2 : cexp (s * I) * I - I = (cexp (I * s) - 1) * I := by rw [mul_comm I]; ring
    rw [h2, norm_mul, norm_I, mul_one]
    simpa [abs_of_nonneg hs.1] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := s)

open Complex in
private lemma norm_cis_sub_quadratic_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖cexp (x * I) - 1 - x * I + x ^ 2 / 2‖ ≤ x ^ 3 / 6 := by
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
    (f := fun s : ℝ ↦ cexp (s * I) - 1 - s * I + (s : ℂ) ^ 2 / 2)
    (f' := fun s : ℝ ↦ cexp (s * I) * I - I + s)
    (B := fun s ↦ s ^ 3 / 6) (B' := fun s ↦ s ^ 2 / 2) (by fun_prop) (fun s _ ↦ ?_) (by simp)
    (fun s ↦ ?_) (fun s hs ↦ ?_) (Set.right_mem_Icc.2 hx)
  · have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * I) I s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const I
    have h2 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ 2 / 2) (s : ℂ) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.pow 2).div_const 2
    exact ((((hasDerivAt_cis s).sub_const 1).sub h1).add h2).hasDerivWithinAt
  · convert (hasDerivAt_pow 3 s).div_const 6 using 1
    push_cast
    ring
  · have h2 : cexp (s * I) * I - I + s = (cexp (s * I) - 1 - s * I) * I := by
      linear_combination (s : ℂ) * I_sq
    rw [h2, norm_mul, norm_I, mul_one]
    exact norm_cis_sub_linear_le hs.1

open Complex in
private lemma norm_cis_sub_quadratic_le (x : ℝ) :
    ‖cexp (x * I) - 1 - x * I + x ^ 2 / 2‖ ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact norm_cis_sub_quadratic_le_of_nonneg hx
  · have h := norm_cis_sub_quadratic_le_of_nonneg (neg_nonneg.2 hx)
    rw [abs_of_nonpos hx]
    rw [← Complex.norm_conj] at h
    refine le_of_eq_of_le (congrArg _ ?_) h
    simp [← Complex.exp_conj, sub_eq_add_neg, Complex.conj_ofNat]

private lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 4) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  have h := Real.sin_gt_sub_cube (x := x / 2) (by positivity)
  have h0 : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
    have : 0 ≤ x * (24 - x ^ 2) := mul_nonneg hx (by nlinarith)
    nlinarith
  have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (x / 2)
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith
  have h3 := pow_le_pow_left₀ h0 h.le 2
  rw [hc]
  nlinarith [sq_nonneg (x ^ 3)]

private lemma cos_le_cubic (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + |x| ^ 3 / 10 := by
  rw [← Real.cos_abs, ← sq_abs x]
  generalize hz : |x| = z
  have hz0 : 0 ≤ z := hz ▸ abs_nonneg x
  rcases le_total z (12 / 5) with h | h
  · refine (cos_le_quartic hz0 (by linarith)).trans ?_
    have := mul_nonneg (pow_nonneg hz0 3) (sub_nonneg.2 h)
    nlinarith
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := z - Real.pi)
    rw [Real.cos_sub_pi] at h1
    have hp1 := Real.pi_gt_d4
    have hp2 := Real.pi_lt_d4
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (z - 4133 / 1000)),
      mul_nonneg hz0 (sub_nonneg.2 hp1.le), sq_nonneg (z - 4133 / 1000)]

variable {μ : Measure ℝ}

private lemma integrable_abs_of_law (hμ : IsStandardizedLaw μ) : Integrable (fun x ↦ |x|) μ := by
  have := hμ.probability
  exact (hμ.third_moment.integrable (by norm_num)).abs

private lemma integrable_id_of_law (hμ : IsStandardizedLaw μ) : Integrable (fun x ↦ x) μ := by
  have := hμ.probability
  exact hμ.third_moment.integrable (by norm_num)

private lemma memLp_two_of_law (hμ : IsStandardizedLaw μ) : MemLp (id : ℝ → ℝ) 2 μ := by
  have := hμ.probability
  exact hμ.third_moment.mono_exponent (by norm_num)

private lemma integrable_sq_of_law (hμ : IsStandardizedLaw μ) : Integrable (fun x ↦ x ^ 2) μ :=
  (memLp_two_of_law hμ).integrable_sq

private lemma integral_sq_of_law (hμ : IsStandardizedLaw μ) : ∫ x, x ^ 2 ∂μ = 1 := by
  have := hμ.probability
  have h := variance_eq_integral (μ := μ) (X := id) measurable_id.aemeasurable
  rw [hμ.variance_one] at h
  simpa [hμ.mean_zero] using h.symm

private lemma one_le_thirdMoment (hμ : IsStandardizedLaw μ) : 1 ≤ thirdMoment μ := by
  have := hμ.probability
  have h : ∫ x, x ^ 2 ∂μ ≤ ∫ x, (1 / 3 + 2 / 3 * |x| ^ 3) ∂μ := by
    refine integral_mono (integrable_sq_of_law hμ)
      ((integrable_const _).add ((thirdMoment_integrable hμ).const_mul _)) fun x ↦ ?_
    change x ^ 2 ≤ 1 / 3 + 2 / 3 * |x| ^ 3
    rw [← sq_abs x]
    nlinarith [mul_nonneg (sq_nonneg (|x| - 1)) (by positivity : (0 : ℝ) ≤ 2 * |x| + 1)]
  rw [integral_sq_of_law hμ, integral_add (integrable_const _)
    ((thirdMoment_integrable hμ).const_mul _), integral_const_mul] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  unfold thirdMoment
  linarith

private lemma integral_abs_le_one (hμ : IsStandardizedLaw μ) : ∫ x, |x| ∂μ ≤ 1 := by
  have := hμ.probability
  have h : ∫ x, |x| ∂μ ≤ ∫ x, (1 / 2 + 1 / 2 * x ^ 2) ∂μ := by
    refine integral_mono (integrable_abs_of_law hμ)
      ((integrable_const _).add ((integrable_sq_of_law hμ).const_mul _)) fun x ↦ ?_
    change |x| ≤ 1 / 2 + 1 / 2 * x ^ 2
    rw [← sq_abs x]
    nlinarith [sq_nonneg (|x| - 1)]
  rw [integral_add (integrable_const _) ((integrable_sq_of_law hμ).const_mul _),
    integral_const_mul, integral_sq_of_law hμ] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  linarith

open Complex in
private lemma norm_charFun_sub_quadratic_le (hμ : IsStandardizedLaw μ) {u : ℝ} (hu : 0 ≤ u) :
    ‖charFun μ u - ((1 - u ^ 2 / 2 : ℝ) : ℂ)‖ ≤ thirdMoment μ * u ^ 3 / 6 := by
  have := hμ.probability
  have hi1 : Integrable (fun x : ℝ ↦ cexp ((u * x : ℝ) * I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ (norm_exp_ofReal_mul_I _).le)
  have hx : Integrable (fun x : ℝ ↦ (x : ℂ)) μ := (integrable_id_of_law hμ).ofReal
  have hx2 : Integrable (fun x : ℝ ↦ (x : ℂ) ^ 2) μ := by
    simpa using (integrable_sq_of_law hμ).ofReal (𝕜 := ℂ)
  have hi3 : Integrable (fun x : ℝ ↦ (1 : ℂ) + u * I * x) μ :=
    (integrable_const _).add (hx.const_mul _)
  have hi2 : Integrable (fun x : ℝ ↦ (1 : ℂ) + u * I * x - u ^ 2 / 2 * (x : ℂ) ^ 2) μ :=
    hi3.sub (hx2.const_mul _)
  have hval : ∫ x : ℝ, ((1 : ℂ) + u * I * x - u ^ 2 / 2 * (x : ℂ) ^ 2) ∂μ =
      ((1 - u ^ 2 / 2 : ℝ) : ℂ) := by
    have h1 : ∫ x : ℝ, (x : ℂ) ∂μ = 0 := by
      rw [integral_complex_ofReal, hμ.mean_zero, ofReal_zero]
    have h2 : ∫ x : ℝ, (x : ℂ) ^ 2 ∂μ = 1 := by
      have := integral_complex_ofReal (μ := μ) (f := fun x : ℝ ↦ x ^ 2)
      simpa [integral_sq_of_law hμ] using this
    rw [integral_sub hi3 (hx2.const_mul _),
      integral_add (integrable_const _) (hx.const_mul _), integral_const_mul, integral_const_mul,
      h1, h2]
    simp
  have hc : charFun μ u = ∫ x : ℝ, cexp ((u * x : ℝ) * I) ∂μ := by
    rw [charFun_apply_real]
    simp
  rw [hc, ← hval, ← integral_sub hi1 hi2]
  have h3 : thirdMoment μ * u ^ 3 / 6 = ∫ x, u ^ 3 / 6 * |x| ^ 3 ∂μ := by
    rw [integral_const_mul, thirdMoment]
    ring
  rw [h3]
  refine norm_integral_le_of_norm_le ((thirdMoment_integrable hμ).const_mul _)
    (ae_of_all _ fun x ↦ ?_)
  have h := norm_cis_sub_quadratic_le (u * x)
  rw [abs_mul, abs_of_nonneg hu, mul_pow] at h
  refine le_trans (le_of_eq (congrArg _ ?_)) (h.trans (le_of_eq (by ring)))
  push_cast
  ring

private lemma cos_sub_le_poly {u : ℝ} (hu : 0 ≤ u) (x y : ℝ) :
    Real.cos (u * x) * Real.cos (u * y) + Real.sin (u * x) * Real.sin (u * y) ≤
      1 - u ^ 2 / 2 * (x ^ 2 - 2 * x * y + y ^ 2) + u ^ 3 / 10 *
        (|x| ^ 3 + x ^ 2 * |y| - 2 * (x * |x|) * y - 2 * x * (y * |y|) + |x| * y ^ 2 +
          |y| ^ 3) := by
  rw [← Real.cos_sub, ← mul_sub]
  refine (cos_le_cubic _).trans ?_
  rw [abs_mul, abs_of_nonneg hu, mul_pow, mul_pow]
  have h1 : |x - y| ^ 3 ≤ (x - y) ^ 2 * (|x| + |y|) := by
    rw [pow_succ, sq_abs]
    exact mul_le_mul_of_nonneg_left (abs_sub x y) (sq_nonneg _)
  have h2 : (x - y) ^ 2 * (|x| + |y|) = |x| ^ 3 + x ^ 2 * |y| - 2 * (x * |x|) * y -
      2 * x * (y * |y|) + |x| * y ^ 2 + |y| ^ 3 := by
    have hx := sq_abs x
    have hy := sq_abs y
    linear_combination (-|x|) * hx - |y| * hy
  rw [← h2]
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ u ^ 3 / 10)
  nlinarith

end CharFun

section Beurling

open Set Filter Topology intervalIntegral

/-- The Fourier weight of the odd part of the smoothing majorant. -/
private noncomputable def bw (t : ℝ) : ℝ :=
  (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) + 1 / Real.pi

/-- The odd part of the smoothing majorant of the sign function. -/
private noncomputable def bOdd (x : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, bw t * Real.sin (2 * Real.pi * x * t)

/-- The Fejér kernel, the even part of the smoothing majorant. -/
private noncomputable def bEven (x : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (2 * Real.pi * x * t)

private lemma sin_pi_mul_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < Real.sin (Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma pi_cot_le {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Real.pi * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) ≤
      1 / t - 2 * t / (1 - t ^ 2) - 32 / 25 * t := by
  have hz : (t : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨m, hm⟩
    have hm' : (m : ℝ) = t := by exact_mod_cast hm
    have h2 : (0 : ℤ) < m := by exact_mod_cast hm'.symm ▸ h0
    have h3 : m < (1 : ℤ) := by exact_mod_cast hm'.symm ▸ h1
    omega
  have hsum := (Summable.hasSum_iff_tendsto_nat (summable_cotTerm hz)).mpr
    (tendsto_logDeriv_euler_cot_sub hz)
  have hre := Complex.hasSum_re hsum
  have hterm : ∀ n : ℕ, (cotTerm (t : ℂ) n).re = -(2 * t / ((n + 1 : ℝ) ^ 2 - t ^ 2)) := by
    intro n
    rw [cotTerm_identity hz n]
    have hn : (n + 1 : ℝ) ^ 2 - t ^ 2 ≠ 0 := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith
    have : (2 * (t : ℂ) * (1 / ((t + (n + 1)) * (t - (n + 1))))) =
        ((-(2 * t / ((n + 1 : ℝ) ^ 2 - t ^ 2)) : ℝ) : ℂ) := by
      push_cast
      rw [show ((t : ℂ) + (n + 1)) * (t - (n + 1)) = -((n + 1 : ℂ) ^ 2 - (t : ℂ) ^ 2) by ring,
        one_div, inv_neg]
      ring
    rw [this, Complex.ofReal_re]
  have hlim : ((Real.pi : ℂ) * Complex.cot (Real.pi * t) - 1 / t).re =
      Real.pi * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) - 1 / t := by
    have : (Real.pi : ℂ) * Complex.cot (Real.pi * t) - 1 / t =
        ((Real.pi * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) - 1 / t : ℝ) : ℂ) := by
      rw [Complex.cot]
      push_cast
      ring
    rw [this, Complex.ofReal_re]
  rw [hlim] at hre
  simp only [hterm] at hre
  have hzeta : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
    simpa using this
  have hzeta2 : HasSum (fun n : ℕ ↦ 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) 1).2 hzeta
    simpa using this
  have hre2 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
    -(2 * t / ((n + 1 : ℝ) ^ 2 - t ^ 2))) 1).2 hre
  have hle := hasSum_le (fun n : ℕ ↦ ?_) hre2 (hzeta2.mul_left (-(2 * t)))
  · have hp : (9.8596 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, one_pow] at hle
    nlinarith
  · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h5 : 0 < ((n + 1 : ℕ) + 1 : ℝ) ^ 2 - t ^ 2 := by
      push_cast
      nlinarith
    have h6 : 1 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (((n + 1 : ℕ) + 1 : ℝ) ^ 2 - t ^ 2) := by
      refine one_div_le_one_div_of_le h5 ?_
      push_cast
      nlinarith [sq_nonneg t]
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * t)
    calc -(2 * t / (((n + 1 : ℕ) + 1 : ℝ) ^ 2 - t ^ 2))
        = -(2 * t * (1 / (((n + 1 : ℕ) + 1 : ℝ) ^ 2 - t ^ 2))) := by ring
      _ ≤ -(2 * t * (1 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2)) := neg_le_neg h7
      _ = -(2 * t) * (1 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2) := by ring

private lemma bw_nonneg {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 ≤ bw t := by
  have hs := sin_pi_mul_pos h0 h1
  have hp := Real.pi_pos
  unfold bw
  rcases le_total t (1 / 2) with h | h
  · have hc : 0 ≤ Real.cos (Real.pi * t) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have : 0 ≤ 1 - t := by linarith
    positivity
  · -- `u cos u ≤ sin u` at `u = π (1 - t)`
    have hu0 : 0 < Real.pi * (1 - t) := by nlinarith
    have hu1 : |Real.pi * (1 - t)| ≤ Real.pi / 2 := by
      rw [abs_of_pos hu0]
      nlinarith
    have hsin : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    have hcos : Real.cos (Real.pi * (1 - t)) = -Real.cos (Real.pi * t) := by
      rw [mul_sub, mul_one, Real.cos_pi_sub]
    have hkey : Real.pi * (1 - t) * Real.cos (Real.pi * (1 - t)) ≤
        Real.sin (Real.pi * (1 - t)) := by
      rcases hu1.eq_or_lt with h2 | h2
      · rw [abs_of_pos hu0] at h2
        rw [h2]
        simp
      · have h3 := Real.cos_le_sinc h2
        rw [Real.sinc_of_ne_zero hu0.ne', le_div_iff₀ hu0] at h3
        linarith
    rw [hsin, hcos] at hkey
    generalize Real.sin (Real.pi * t) = s at hs hkey ⊢
    generalize Real.cos (Real.pi * t) = c at hkey ⊢
    have : (1 - t) * (c / s) + 1 / Real.pi = (s + Real.pi * (1 - t) * c) / (Real.pi * s) := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)

private lemma bw_le {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    bw t ≤ (1 - t) / (Real.pi * t) * ((1 + 2 * t) / (1 + t) - 32 / 25 * t ^ 2) := by
  have hp := Real.pi_pos
  have h := mul_le_mul_of_nonneg_left (pi_cot_le h0 h1) (by linarith : 0 ≤ 1 - t)
  have ht : 0 < 1 - t := by linarith
  have ht2 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  have e1 : bw t = ((1 - t) * (Real.pi * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t))) + 1) /
      Real.pi := by
    unfold bw
    field_simp
  have e2 : (1 - t) / (Real.pi * t) * ((1 + 2 * t) / (1 + t) - 32 / 25 * t ^ 2) =
      ((1 - t) * (1 / t - 2 * t / (1 - t ^ 2) - 32 / 25 * t) + 1) / Real.pi := by
    rw [ht2]
    field_simp
    ring
  rw [e1, e2]
  gcongr

/-- The quartic majorant of the normalized smoothing weight. -/
private noncomputable def bR (t : ℝ) : ℝ :=
  1 + t + 27 / 10 * t ^ 2 - 31 / 10 * t ^ 3 + 8 / 5 * t ^ 4

private lemma weight_sq_le {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    bw t ^ 2 + (1 - t) ^ 2 ≤ ((1 - t) / (Real.pi * t) * bR t) ^ 2 := by
  have hp := Real.pi_pos
  have ht : 0 < 1 - t := by linarith
  set A := (1 + 2 * t) / (1 + t) - 32 / 25 * t ^ 2 with hA
  have h2 : bw t ^ 2 ≤ ((1 - t) / (Real.pi * t) * A) ^ 2 :=
    pow_le_pow_left₀ (bw_nonneg h0 h1) (bw_le h0 h1) 2
  have hpi : Real.pi ^ 2 ≤ 9.8697 := by nlinarith [Real.pi_lt_d4, Real.pi_gt_d4]
  have key : A ^ 2 + Real.pi ^ 2 * t ^ 2 ≤ bR t ^ 2 := by
    have h3 : A ^ 2 + 9.8697 * t ^ 2 ≤ bR t ^ 2 := by
      have hA' : A = ((1 + 2 * t) - 32 / 25 * t ^ 2 * (1 + t)) / (1 + t) := by
        rw [hA]
        field_simp
      rw [hA', div_pow, ← sub_nonneg]
      have h4 : bR t ^ 2 - (((1 + 2 * t) - 32 / 25 * t ^ 2 * (1 + t)) ^ 2 / (1 + t) ^ 2 +
          9.8697 * t ^ 2) = (bR t ^ 2 * (1 + t) ^ 2 -
            ((1 + 2 * t) - 32 / 25 * t ^ 2 * (1 + t)) ^ 2 -
            9.8697 * t ^ 2 * (1 + t) ^ 2) / (1 + t) ^ 2 := by
        field_simp
        ring
      rw [h4]
      refine div_nonneg ?_ (by positivity)
      have h5 : bR t ^ 2 * (1 + t) ^ 2 - ((1 + 2 * t) - 32 / 25 * t ^ 2 * (1 + t)) ^ 2 -
          9.8697 * t ^ 2 * (1 + t) ^ 2 =
        t ^ 2 * (903/10000 * (1 - t) ^ 18 + 1783/500 * t * (1 - t) ^ 17 +
          12377/250 * t ^ 2 * (1 - t) ^ 16 + 1859/5 * t ^ 3 * (1 - t) ^ 15 +
          4446059/2500 * t ^ 4 * (1 - t) ^ 14 + 3676913/625 * t ^ 5 * (1 - t) ^ 13 +
          35246829/2500 * t ^ 6 * (1 - t) ^ 12 + 15707664/625 * t ^ 7 * (1 - t) ^ 11 +
          168750413/5000 * t ^ 8 * (1 - t) ^ 10 + 42720459/1250 * t ^ 9 * (1 - t) ^ 9 +
          64452683/2500 * t ^ 10 * (1 - t) ^ 8 + 8772647/625 * t ^ 11 * (1 - t) ^ 7 +
          12850027/2500 * t ^ 12 * (1 - t) ^ 6 + 659747/625 * t ^ 13 * (1 - t) ^ 5 +
          124859/2500 * t ^ 14 * (1 - t) ^ 4 + 2322/625 * t ^ 15 * (1 - t) ^ 3 +
          232071/10000 * t ^ 16 * (1 - t) ^ 2 + 24391/2500 * t ^ 17 * (1 - t) +
          3219/2500 * t ^ 18) := by
        unfold bR
        ring
      rw [h5]
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg t)]
  calc bw t ^ 2 + (1 - t) ^ 2
      ≤ ((1 - t) / (Real.pi * t) * A) ^ 2 + (1 - t) ^ 2 := by linarith
    _ = ((1 - t) / (Real.pi * t)) ^ 2 * (A ^ 2 + Real.pi ^ 2 * t ^ 2) := by
        field_simp
    _ ≤ ((1 - t) / (Real.pi * t)) ^ 2 * bR t ^ 2 := by gcongr
    _ = _ := by ring

end Beurling

section Majorant

open Set Filter Topology

private lemma measurable_bw : Measurable bw := by
  unfold bw
  fun_prop

private lemma bw_mul_le_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : bw t * t ≤ 1 := by
  have hp := Real.pi_gt_three
  have h := mul_le_mul_of_nonneg_right (bw_le h0 h1) h0.le
  refine h.trans ?_
  have h2 : (1 + 2 * t) / (1 + t) ≤ 3 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h3 : (1 - t) / (Real.pi * t) * ((1 + 2 * t) / (1 + t) - 32 / 25 * t ^ 2) * t =
      (1 - t) / Real.pi * ((1 + 2 * t) / (1 + t) - 32 / 25 * t ^ 2) := by
    field_simp
  rw [h3]
  have h4 : (1 - t) / Real.pi ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h5 : 0 ≤ (1 - t) / Real.pi := div_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg t]

private lemma abs_bw_mul_sin_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    |bw t * Real.sin (z * t)| ≤ |z| := by
  have h1 := bw_nonneg ht.1 ht.2
  have h2 := bw_mul_le_one ht.1 ht.2
  rw [abs_mul, abs_of_nonneg h1]
  have h3 : |Real.sin (z * t)| ≤ |z| * t := by
    refine Real.abs_sin_le_abs.trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos ht.1]
  calc bw t * |Real.sin (z * t)| ≤ bw t * (|z| * t) := by gcongr
    _ = |z| * (bw t * t) := by ring
    _ ≤ |z| * 1 := by gcongr
    _ = |z| := mul_one _

private lemma intervalIntegrable_bw_sin (z : ℝ) :
    IntervalIntegrable (fun t ↦ bw t * Real.sin (z * t)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := |z|) (by simp)
    ((measurable_bw.mul (by fun_prop)).aestronglyMeasurable) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ abs_bw_mul_sin_le ht z

private lemma integral_one_sub_mul_cos {w : ℝ} (hw : w ≠ 0) :
    ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (w * t) = (1 - Real.cos w) / w ^ 2 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ ↦ (1 - s) * Real.sin (w * s) / w - Real.cos (w * s) / w ^ 2)
      ((1 - t) * Real.cos (w * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ w * s) w t := by
      simpa using (hasDerivAt_id t).const_mul w
    have h2 := (((hasDerivAt_id t).const_sub 1).mul h1.sin).div_const w
    have h3 := h1.cos.div_const (w ^ 2)
    have h4 : HasDerivAt
        (fun s : ℝ ↦ (1 - s) * Real.sin (w * s) / w - Real.cos (w * s) / w ^ 2) _ t := h2.sub h3
    refine h4.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * Real.cos (w * t)).intervalIntegrable _ _)]
  simp
  ring

private lemma integral_sin_mul {w : ℝ} (hw : w ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.sin (w * t) = (1 - Real.cos w) / w := by
  rw [intervalIntegral.integral_comp_mul_left (fun s ↦ Real.sin s) hw, integral_sin]
  simp
  ring

private lemma one_sub_cos_eq (x : ℝ) :
    1 - Real.cos (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) ^ 2 := by
  have h1 := Real.cos_two_mul (Real.pi * x)
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * x)
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, h1]
  linarith

private lemma bEven_eq {x : ℝ} (hx : x ≠ 0) :
    bEven x = Real.sin (Real.pi * x) ^ 2 / (Real.pi ^ 2 * x ^ 2) := by
  have hp := Real.pi_pos.ne'
  rw [bEven, integral_one_sub_mul_cos (by positivity), one_sub_cos_eq]
  field_simp

private lemma bEven_zero : bEven 0 = 1 := by
  have h : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    norm_num
  simp only [bEven, mul_zero, zero_mul, Real.cos_zero, mul_one, h]
  norm_num

private lemma bOdd_zero : bOdd 0 = 0 := by simp [bOdd]

private lemma bEven_neg (x : ℝ) : bEven (-x) = bEven x := by
  simp only [bEven, mul_neg, neg_mul, Real.cos_neg]

private lemma bOdd_neg (x : ℝ) : bOdd (-x) = -bOdd x := by
  simp only [bOdd, mul_neg, neg_mul, Real.sin_neg, intervalIntegral.integral_neg]

private lemma bEven_nonneg (x : ℝ) : 0 ≤ bEven x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [bEven_zero]
    norm_num
  · rw [bEven_eq hx]
    positivity

private lemma bw_mul_sin_sub {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    bw t * Real.sin (2 * Real.pi * (x + 1) * t) - bw t * Real.sin (2 * Real.pi * x * t) =
      (1 - t) * Real.cos (2 * Real.pi * (x + 1) * t) + (1 - t) * Real.cos (2 * Real.pi * x * t) +
        (1 / Real.pi * Real.sin (2 * Real.pi * (x + 1) * t) -
          1 / Real.pi * Real.sin (2 * Real.pi * x * t)) := by
  unfold bw
  rcases ht.2.eq_or_lt with rfl | h1
  · simp
  have hs := (sin_pi_mul_pos ht.1 h1).ne'
  have e : 2 * Real.pi * (x + 1) * t = 2 * Real.pi * x * t + 2 * (Real.pi * t) := by ring
  rw [e, Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
  generalize 2 * Real.pi * x * t = θ
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * t)
  generalize Real.sin (Real.pi * t) = s at hs h2 ⊢
  generalize Real.cos (Real.pi * t) = c at h2 ⊢
  have h3 : c ^ 2 = 1 - s ^ 2 := by linarith
  field_simp
  ring_nf
  simp only [show c ^ 3 = c * c ^ 2 by ring, h3]
  ring

private lemma bOdd_succ_sub (x : ℝ) :
    bOdd (x + 1) - bOdd x = bEven (x + 1) + bEven x +
      2 / Real.pi * ((∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (x + 1) * t)) -
        ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * x * t)) := by
  have hc : ∀ z : ℝ, IntervalIntegrable (fun t : ℝ ↦ (1 - t) * Real.cos (z * t)) volume 0 1 :=
    fun z ↦ (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * Real.cos (z * t)).intervalIntegrable
      _ _
  have hs : ∀ z : ℝ, IntervalIntegrable (fun t : ℝ ↦ 1 / Real.pi * Real.sin (z * t)) volume 0 1 :=
    fun z ↦ (by fun_prop :
      Continuous fun t : ℝ ↦ 1 / Real.pi * Real.sin (z * t)).intervalIntegrable _ _
  have h : (∫ t in (0 : ℝ)..1, bw t * Real.sin (2 * Real.pi * (x + 1) * t)) -
      ∫ t in (0 : ℝ)..1, bw t * Real.sin (2 * Real.pi * x * t) =
      ((∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (2 * Real.pi * (x + 1) * t)) +
        ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (2 * Real.pi * x * t)) +
      (1 / Real.pi * (∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (x + 1) * t)) -
        1 / Real.pi * ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * x * t)) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_bw_sin _)
      (intervalIntegrable_bw_sin _), ← intervalIntegral.integral_add (hc _) (hc _),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hs _) (hs _),
      ← intervalIntegral.integral_add ((hc _).add (hc _)) ((hs _).sub (hs _))]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [uIoc_of_le zero_le_one] at ht
    exact bw_mul_sin_sub ht x
  unfold bOdd bEven
  linear_combination 2 * h

private lemma bOdd_succ_sub_of_pos {x : ℝ} (hx : 0 < x) :
    bOdd (x + 1) - bOdd x =
      Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2 * (1 / (x ^ 2 * (x + 1) ^ 2)) := by
  have hp := Real.pi_pos
  have hx1 : 0 < x + 1 := by linarith
  have hsin : Real.sin (Real.pi * (x + 1)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
    rw [mul_add, mul_one, Real.sin_add_pi]
    ring
  rw [bOdd_succ_sub, bEven_eq hx.ne', bEven_eq hx1.ne', integral_sin_mul (by positivity),
    integral_sin_mul (by positivity), one_sub_cos_eq, one_sub_cos_eq, hsin]
  field_simp
  ring

private lemma bOdd_le_succ {x : ℝ} (hx : 0 < x) : bOdd x ≤ bOdd (x + 1) := by
  have h := bOdd_succ_sub_of_pos hx
  have : 0 ≤ Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2 * (1 / (x ^ 2 * (x + 1) ^ 2)) := by
    positivity
  linarith

private lemma bOdd_add_bEven_succ_le {x : ℝ} (hx : 0 < x) :
    bOdd (x + 1) + bEven (x + 1) ≤ bOdd x + bEven x := by
  have hp := Real.pi_pos
  have hx1 : 0 < x + 1 := by linarith
  have h := bOdd_succ_sub_of_pos hx
  have hsin : Real.sin (Real.pi * (x + 1)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
    rw [mul_add, mul_one, Real.sin_add_pi]
    ring
  have h2 : bEven x - bEven (x + 1) - (bOdd (x + 1) - bOdd x) =
      Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2 * (2 * x / (x ^ 2 * (x + 1) ^ 2)) := by
    rw [h, bEven_eq hx.ne', bEven_eq hx1.ne', hsin]
    field_simp
    ring
  have h3 : 0 ≤ Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2 * (2 * x / (x ^ 2 * (x + 1) ^ 2)) := by
    positivity
  linarith

private lemma bOdd_natCast_succ (n : ℕ) : bOdd (n + 1 : ℝ) = 1 := by
  induction n with
  | zero =>
    have h := bOdd_succ_sub 0
    have h1 : bEven (0 + 1) = 0 := by
      rw [zero_add, bEven_eq one_ne_zero]
      simp
    have h2 : ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (0 + 1) * t) = 0 := by
      rw [integral_sin_mul (by have := Real.pi_pos; positivity)]
      simp
    have h3 : ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * 0 * t) = 0 := by simp
    rw [h1, h2, h3, bEven_zero, bOdd_zero] at h
    simpa using h
  | succ n ih =>
    have h := bOdd_succ_sub_of_pos (by positivity : (0 : ℝ) < n + 1)
    have h1 : Real.sin (Real.pi * (n + 1 : ℝ)) = 0 := by
      have := Real.sin_nat_mul_pi (n + 1)
      push_cast at this
      rwa [mul_comm] at this
    rw [h1, ih] at h
    push_cast
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul] at h
    linarith

open Complex FourierTransform in
private lemma tendsto_bOdd_add_nat_sub (x : ℝ) :
    Tendsto (fun n : ℕ ↦ bOdd (x + n) - bOdd n) atTop (𝓝 0) := by
  set H : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator
    fun t ↦ (bw t : ℂ) * (cexp ((2 * Real.pi * x * t : ℝ) * I) - 1) with hH
  have hmeas : Measurable H := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    exact (measurable_ofReal.comp measurable_bw).mul (by fun_prop)
  have hHi : Integrable H := by
    rw [hH, integrable_indicator_iff measurableSet_Ioo]
    refine Measure.integrableOn_of_bounded (M := |2 * Real.pi * x|) (by simp) ?_ ?_
    · exact ((measurable_ofReal.comp measurable_bw).mul (by fun_prop)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      have h1 := bw_nonneg ht.1 ht.2
      have h2 := bw_mul_le_one ht.1 ht.2
      have h3 : ‖cexp ((2 * Real.pi * x * t : ℝ) * I) - 1‖ ≤ |2 * Real.pi * x| * t := by
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x * t)
        rw [mul_comm I] at this
        refine this.trans (le_of_eq ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
      rw [norm_mul, norm_real, Real.norm_of_nonneg h1]
      calc bw t * ‖cexp ((2 * Real.pi * x * t : ℝ) * I) - 1‖
          ≤ bw t * (|2 * Real.pi * x| * t) := by gcongr
        _ = |2 * Real.pi * x| * (bw t * t) := by ring
        _ ≤ |2 * Real.pi * x| * 1 := by gcongr
        _ = _ := mul_one _
  have hRL := (Real.tendsto_integral_exp_smul_cocompact H).comp
    ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_right atBot_le_cocompact :
      Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop (cocompact ℝ))
  have him := (Complex.continuous_im.tendsto 0).comp hRL
  have h2 := him.const_mul 2
  simp only [zero_im, mul_zero] at h2
  refine h2.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  have hint : Integrable fun t : ℝ ↦ Real.fourierChar (-(t * -(n : ℝ))) • H t :=
    hHi.norm.mono' (by
      refine (Continuous.aestronglyMeasurable ?_).smul hmeas.aestronglyMeasurable
      fun_prop) (ae_of_all _ fun t ↦ by rw [Circle.norm_smul])
  have h3 := integral_im hint
  simp only [RCLike.im_to_complex] at h3
  rw [← h3, bOdd, bOdd, ← mul_sub, ← intervalIntegral.integral_sub (intervalIntegrable_bw_sin _)
    (intervalIntegrable_bw_sin _), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · simp only [hH, indicator_of_mem ht]
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have e1 : cexp (↑(2 * Real.pi * -(t * -(n : ℝ))) * I) *
        ((bw t : ℂ) * (cexp ((2 * Real.pi * x * t : ℝ) * I) - 1)) =
        (bw t : ℂ) * (cexp ((2 * Real.pi * (x + n) * t : ℝ) * I) -
          cexp ((2 * Real.pi * n * t : ℝ) * I)) := by
      have e2 : cexp ((2 * Real.pi * (x + n) * t : ℝ) * I) =
          cexp (↑(2 * Real.pi * -(t * -(n : ℝ))) * I) * cexp ((2 * Real.pi * x * t : ℝ) * I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have e3 : ((2 * Real.pi * n * t : ℝ) : ℂ) = ↑(2 * Real.pi * -(t * -(n : ℝ))) := by
        push_cast
        ring
      rw [e2, e3]
      ring
    rw [e1, im_ofReal_mul, sub_im, exp_ofReal_mul_I_im,
      exp_ofReal_mul_I_im, mul_sub]
  · simp [hH, indicator_of_notMem ht]

private lemma tendsto_bOdd_add_nat (x : ℝ) :
    Tendsto (fun n : ℕ ↦ bOdd (x + n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ bOdd n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    push_cast
    exact (bOdd_natCast_succ m).symm
  simpa using (tendsto_bOdd_add_nat_sub x).add h1

private lemma bEven_le_one (x : ℝ) : bEven x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [bEven_zero]
  · have := Real.pi_pos
    rw [bEven_eq hx, div_le_one (by positivity), ← mul_pow]
    exact sq_le_sq.2 Real.abs_sin_le_abs

private lemma bEven_le (x : ℝ) : bEven x ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have hp := Real.pi_gt_three
  have h1 := bEven_le_one x
  have h2 : bEven x * x ^ 2 ≤ 1 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [bEven_eq hx]
      have : Real.sin (Real.pi * x) ^ 2 / (Real.pi ^ 2 * x ^ 2) * x ^ 2 =
          Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2 := by
        field_simp
      rw [this, div_le_one (by positivity)]
      nlinarith [Real.sin_sq_le_one (Real.pi * x)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

private lemma tendsto_bEven_add_nat (x : ℝ) :
    Tendsto (fun n : ℕ ↦ bEven (x + n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ 2 * (1 + (x + (n : ℝ)) ^ 2)⁻¹) atTop (𝓝 (2 * 0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop two_ne_zero).comp h1))).const_mul 2
  rw [mul_zero] at h2
  exact squeeze_zero (fun _ ↦ bEven_nonneg _) (fun _ ↦ bEven_le _) h2

private lemma bOdd_le_one {x : ℝ} (hx : 0 < x) : bOdd x ≤ 1 := by
  have hm : Monotone fun n : ℕ ↦ bOdd (x + n) := monotone_nat_of_le_succ fun n ↦ by
    have := bOdd_le_succ (by positivity : 0 < x + (n : ℝ))
    push_cast
    rwa [← add_assoc]
  simpa using hm.ge_of_tendsto (tendsto_bOdd_add_nat x) 0

private lemma one_le_bOdd_add_bEven {x : ℝ} (hx : 0 < x) : 1 ≤ bOdd x + bEven x := by
  have hm : Antitone fun n : ℕ ↦ bOdd (x + n) + bEven (x + n) := antitone_nat_of_succ_le fun n ↦ by
    have := bOdd_add_bEven_succ_le (by positivity : 0 < x + (n : ℝ))
    push_cast
    rwa [← add_assoc]
  have h := (tendsto_bOdd_add_nat x).add (tendsto_bEven_add_nat x)
  rw [add_zero] at h
  simpa using hm.le_of_tendsto h 0

/-- The excess of the smoothing majorant over the indicator of `[0, ∞)`. -/
private noncomputable def bExc (x : ℝ) : ℝ :=
  (1 + bOdd x + bEven x) / 2 - (Ici (0 : ℝ)).indicator 1 x

private lemma bExc_nonneg (x : ℝ) : 0 ≤ bExc x := by
  unfold bExc
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [indicator_of_notMem (by simpa using hx)]
    have h := bOdd_le_one (neg_pos.2 hx)
    rw [bOdd_neg] at h
    linarith [bEven_nonneg x]
  · simp [bOdd_zero, bEven_zero]
  · rw [indicator_of_mem (by simpa using hx.le), Pi.one_apply]
    linarith [one_le_bOdd_add_bEven hx]

private lemma bExc_le (x : ℝ) : bExc x ≤ bEven x := by
  unfold bExc
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [indicator_of_notMem (by simpa using hx)]
    have h := one_le_bOdd_add_bEven (neg_pos.2 hx)
    rw [bOdd_neg, bEven_neg] at h
    linarith
  · simp [bOdd_zero, bEven_zero]
  · rw [indicator_of_mem (by simpa using hx.le), Pi.one_apply]
    linarith [bOdd_le_one hx, bEven_nonneg x]

private lemma bExc_add_neg {x : ℝ} (hx : x ≠ 0) : bExc x + bExc (-x) = bEven x := by
  unfold bExc
  rw [bOdd_neg, bEven_neg]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [indicator_of_notMem (by simpa using h), indicator_of_mem (by simpa using h.le)]
    simp
    ring
  · rw [indicator_of_mem (by simpa using h.le), indicator_of_notMem (by simpa using h)]
    simp
    ring

end Majorant

section Smoothing

open Set Filter Topology

private lemma measurable_bOdd : Measurable bOdd := by
  have h : StronglyMeasurable
      (Function.uncurry fun x t : ℝ ↦ bw t * Real.sin (2 * Real.pi * x * t)) :=
    ((measurable_bw.comp measurable_snd).mul (by fun_prop)).stronglyMeasurable
  have h2 := (h.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) 1))).const_mul 2
  unfold bOdd
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h2.measurable

private lemma measurable_bEven : Measurable bEven := by
  have h : StronglyMeasurable
      (Function.uncurry fun x t : ℝ ↦ (1 - t) * Real.cos (2 * Real.pi * x * t)) :=
    (by fun_prop : Measurable (Function.uncurry
      fun x t : ℝ ↦ (1 - t) * Real.cos (2 * Real.pi * x * t))).stronglyMeasurable
  have h2 := (h.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) 1))).const_mul 2
  unfold bEven
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h2.measurable

private lemma measurable_bExc : Measurable bExc :=
  (((measurable_const.add measurable_bOdd).add measurable_bEven).div_const 2).sub
    (measurable_one.indicator measurableSet_Ici)

private lemma integrable_bEven : Integrable bEven :=
  (integrable_inv_one_add_sq.const_mul 2).mono' measurable_bEven.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (bEven_nonneg x)]
      exact bEven_le x)

private lemma integrable_bExc : Integrable bExc :=
  integrable_bEven.mono' measurable_bExc.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (bExc_nonneg x)]
      exact bExc_le x)

open Complex FourierTransform in
private lemma integral_bEven : ∫ x, bEven x = 1 := by
  set L : ℝ → ℂ := fun t ↦ ((max 0 (1 - |t|) : ℝ) : ℂ) with hL
  have hLc : Continuous L := by
    rw [hL]
    fun_prop
  have hLs : HasCompactSupport L := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ ?_
    have h1 : 1 ≤ |t| := by
      by_contra h
      exact ht ⟨(abs_lt.1 (not_le.1 h)).1.le, (abs_lt.1 (not_le.1 h)).2.le⟩
    simp only [hL, max_eq_left (by linarith : 1 - |t| ≤ 0), ofReal_zero]
  have hLi : Integrable L := hLc.integrable_of_hasCompactSupport hLs
  have hF : 𝓕 L = fun x ↦ (bEven x : ℂ) := by
    ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hi : Integrable (fun v : ℝ ↦ cexp (↑(-2 * Real.pi * v * x) * I) • L v) :=
      hLi.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun v ↦ by rw [norm_smul, norm_exp_ofReal_mul_I, one_mul])
    have hr := integral_re hi
    have hm := integral_im hi
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, hL, smul_eq_mul, re_mul_ofReal,
      im_mul_ofReal, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at hr hm
    refine Complex.ext ?_ ?_
    · rw [ofReal_re]
      simp only [smul_eq_mul, hL]
      rw [← hr]
      have h1 : ∀ v : ℝ, Real.cos (-2 * Real.pi * v * x) * max 0 (1 - |v|) =
          (fun s : ℝ ↦ Real.cos (2 * Real.pi * x * s) * max 0 (1 - s)) |v| := by
        intro v
        rcases abs_choice v with h | h
        · simp only [h]
          rw [show -2 * Real.pi * v * x = -(2 * Real.pi * x * v) by ring, Real.cos_neg]
        · simp only [h]
          congr 2
          ring
      simp_rw [h1]
      rw [integral_comp_abs (f := fun s : ℝ ↦ Real.cos (2 * Real.pi * x * s) * max 0 (1 - s)),
        bEven, intervalIntegral.integral_of_le zero_le_one,
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)]
      · congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp only [max_eq_right (sub_nonneg.2 hs.2)]
        ring
      · rintro s ⟨hs1, hs2⟩
        have : 1 < s := by
          by_contra h
          exact hs2 ⟨hs1, not_lt.1 h⟩
        simp only [max_eq_left (by linarith : 1 - s ≤ 0), mul_zero]
    · rw [ofReal_im]
      simp only [smul_eq_mul, hL]
      rw [← hm]
      have h1 := integral_neg_eq_self
        (fun v : ℝ ↦ Real.sin (-2 * Real.pi * v * x) * max 0 (1 - |v|)) volume
      have h2 : ∀ v : ℝ, Real.sin (-2 * Real.pi * -v * x) * max 0 (1 - |(-v)|) =
          -(Real.sin (-2 * Real.pi * v * x) * max 0 (1 - |v|)) := by
        intro v
        rw [abs_neg, show -2 * Real.pi * -v * x = -(-2 * Real.pi * v * x) by ring, Real.sin_neg]
        ring
      simp_rw [h2] at h1
      rw [integral_neg] at h1
      linarith
  have hinv := congrFun (hLc.fourierInv_fourier_eq hLi (by
    rw [hF]
    exact integrable_bEven.ofReal)) 0
  rw [hF, Real.fourierInv_eq'] at hinv
  simp only [hL, inner_zero_right, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    abs_zero, sub_zero, zero_le_one, sup_of_le_right, ofReal_one] at hinv
  rw [integral_complex_ofReal] at hinv
  exact_mod_cast hinv

private lemma integral_bExc : ∫ x, bExc x = 1 / 2 := by
  have h1 := integral_neg_eq_self bExc volume
  have h2 : ∫ x, (bExc x + bExc (-x)) = 1 := by
    rw [← integral_bEven]
    refine integral_congr_ae ?_
    have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with x hx
    exact bExc_add_neg hx
  rw [integral_add integrable_bExc integrable_bExc.comp_neg, h1] at h2
  linarith

private lemma integral_bExc_gaussian_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ z, bExc (a * (x - z)) ∂(gaussianReal 0 1) ≤ (√(2 * Real.pi))⁻¹ * (1 / (2 * a)) := by
  have hi : Integrable fun z ↦ bExc (a * (x - z)) :=
    (integrable_bExc.comp_mul_left' ha.ne').comp_sub_left x
  have hpdf : ∀ z, gaussianPDFReal 0 1 z ≤ (√(2 * Real.pi))⁻¹ := by
    intro z
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have := sq_nonneg z
    rw [neg_div]
    linarith [div_nonneg this (by norm_num : (0 : ℝ) ≤ 2)]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  calc ∫ z, gaussianPDFReal 0 1 z • bExc (a * (x - z))
      ≤ ∫ z, (√(2 * Real.pi))⁻¹ * bExc (a * (x - z)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ ?_) (hi.const_mul _)
          (ae_of_all _ fun z ↦ ?_)
        · exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (bExc_nonneg _)
        · exact mul_le_mul_of_nonneg_right (hpdf z) (bExc_nonneg _)
    _ = (√(2 * Real.pi))⁻¹ * (1 / (2 * a)) := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun z ↦ bExc (a * z)) volume x,
          Measure.integral_comp_mul_left, integral_bExc, abs_of_pos (inv_pos.2 ha), smul_eq_mul]
        field_simp

/-- The Fourier kernel of the smoothing majorant at frequency cutoff `T`. -/
private noncomputable def bKer (T x s t : ℝ) : ℝ :=
  bw t * Real.sin (T * (x - s) * t) + (1 - t) * Real.cos (T * (x - s) * t)

private lemma majorant_eq_integral {T : ℝ} (x s : ℝ) :
    (1 + bOdd (T / (2 * Real.pi) * (x - s)) + bEven (T / (2 * Real.pi) * (x - s))) / 2 =
      1 / 2 + ∫ t in Ioo (0 : ℝ) 1, bKer T x s t := by
  have e : 2 * Real.pi * (T / (2 * Real.pi) * (x - s)) = T * (x - s) := by
    have := Real.pi_pos.ne'
    field_simp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  unfold bKer
  rw [intervalIntegral.integral_add (intervalIntegrable_bw_sin _)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (1 - t) * Real.cos (T * (x - s) * t)).intervalIntegrable _ _)]
  simp only [bOdd, bEven, e]
  ring

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private lemma integrable_bKer (hν : Integrable (fun s ↦ s) ν) (T x : ℝ) :
    Integrable (Function.uncurry (bKer T x)) (ν.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hg : Integrable (fun s ↦ |T * (x - s)| + 1) ν :=
    ((((integrable_const x).sub hν).const_mul T).abs).add (integrable_const 1)
  refine (hg.comp_fst (volume.restrict (Ioo (0 : ℝ) 1))).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold bKer
    exact ((measurable_bw.comp measurable_snd).mul (by fun_prop)).add (by fun_prop)
  · have h := Measure.quasiMeasurePreserving_snd (μ := ν)
      (ν := volume.restrict (Ioo (0 : ℝ) 1)) |>.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h] with p hp
    rcases p with ⟨s, t⟩
    change |bw t * Real.sin (T * (x - s) * t) + (1 - t) * Real.cos (T * (x - s) * t)| ≤ _
    refine (abs_add_le _ _).trans (add_le_add (abs_bw_mul_sin_le hp _) ?_)
    rw [abs_mul]
    have h1 : |1 - t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hp.1, hp.2]
    exact (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

open Complex in
private lemma integral_bKer (T x t : ℝ) :
    ∫ s, bKer T x s t ∂ν = bw t * (cexp ((T * t * x : ℝ) * I) * charFun ν (-(T * t))).im +
      (1 - t) * (cexp ((T * t * x : ℝ) * I) * charFun ν (-(T * t))).re := by
  have hi : Integrable (fun s : ℝ ↦ cexp ((T * (x - s) * t : ℝ) * I)) ν :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun s ↦ (norm_exp_ofReal_mul_I _).le)
  have hz : cexp ((T * t * x : ℝ) * I) * charFun ν (-(T * t)) =
      ∫ s : ℝ, cexp ((T * (x - s) * t : ℝ) * I) ∂ν := by
    rw [charFun_apply_real, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    change _ * _ = _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hr := integral_re hi
  have hm := integral_im hi
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im] at hr hm
  have hci : Integrable (fun s ↦ Real.cos (T * (x - s) * t)) ν :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)
  have hsi : Integrable (fun s ↦ Real.sin (T * (x - s) * t)) ν :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun _ ↦ Real.abs_sin_le_one _)
  rw [hz, ← hr, ← hm]
  unfold bKer
  rw [integral_add (hsi.const_mul _) (hci.const_mul _), integral_const_mul, integral_const_mul]

private lemma measureReal_Iic_add (hν : Integrable (fun s ↦ s) ν) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ν.real (Iic x) + ∫ s, bExc (T / (2 * Real.pi) * (x - s)) ∂ν =
      1 / 2 + ∫ t in Ioo (0 : ℝ) 1, ∫ s, bKer T x s t ∂ν := by
  have ha : 0 < T / (2 * Real.pi) := by have := Real.pi_pos; positivity
  have hb : Integrable (fun s ↦ bExc (T / (2 * Real.pi) * (x - s))) ν := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_bExc.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (bExc_nonneg _)]
    exact (bExc_le _).trans (bEven_le_one _)
  have h1 : ν.real (Iic x) = ∫ s, (Iic x).indicator 1 s ∂ν := by
    rw [integral_indicator_one measurableSet_Iic]
  have h2 : ∀ s, (Iic x).indicator (1 : ℝ → ℝ) s + bExc (T / (2 * Real.pi) * (x - s)) =
      1 / 2 + ∫ t in Ioo (0 : ℝ) 1, bKer T x s t := by
    intro s
    rw [← majorant_eq_integral, bExc]
    have h3 : (Iic x).indicator (1 : ℝ → ℝ) s =
        (Ici (0 : ℝ)).indicator 1 (T / (2 * Real.pi) * (x - s)) := by
      by_cases h : s ≤ x
      · rw [indicator_of_mem (by exact h), indicator_of_mem]
        · rfl
        · exact mul_nonneg ha.le (by linarith)
      · rw [indicator_of_notMem (by exact h), indicator_of_notMem]
        exact fun h4 ↦ h (by linarith [nonneg_of_mul_nonneg_right (mem_Ici.1 h4) ha])
    rw [h3]
    ring
  have hind : Integrable ((Iic x).indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have h4 := integrable_bKer hν T x
  have h5 : Integrable (fun s ↦ ∫ t in Ioo (0 : ℝ) 1, bKer T x s t) ν := h4.integral_prod_left
  rw [h1, ← integral_add hind hb]
  simp_rw [h2]
  rw [integral_add (integrable_const _) h5, integral_integral_swap h4]
  simp

open Complex in
private lemma bKer_diff_le {z : ℂ} {t r : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : ‖z‖ ≤ r) :
    bw t * z.im + (1 - t) * z.re ≤ (1 - t) / (Real.pi * t) * bR t * r := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hp := Real.pi_pos
  have h1 : 0 ≤ (1 - t) / (Real.pi * t) := by
    have := ht.1
    have : 0 < 1 - t := by linarith [ht.2]
    positivity
  have hR : 0 ≤ bR t := by
    unfold bR
    have h0 := ht.1
    have h2 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one h0.le ht.2.le (by norm_num)
    have h3 : t ^ 2 ≤ t := by nlinarith [ht.2]
    have h4 : 0 ≤ t ^ 4 := by positivity
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have h2 := weight_sq_le ht.1 ht.2
  have h3 : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
    have h4 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [Complex.sq_norm, normSq_apply] at h4
    linarith
  calc (bw t * z.im + (1 - t) * z.re) ^ 2
      ≤ (bw t ^ 2 + (1 - t) ^ 2) * (z.re ^ 2 + z.im ^ 2) := by
        nlinarith [sq_nonneg (bw t * z.re - (1 - t) * z.im)]
    _ ≤ ((1 - t) / (Real.pi * t) * bR t) ^ 2 * r ^ 2 := by gcongr
    _ = _ := by ring

open Complex in
private lemma measureReal_Iic_sub_le (hν : Integrable (fun s ↦ s) ν) {T : ℝ} (hT : 0 < T) (x : ℝ)
    {G : ℝ → ℝ} (hG : IntegrableOn G (Ioo 0 1))
    (hle : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) / (Real.pi * t) * bR t *
      ‖charFun ν (T * t) - (Real.exp (-((T * t) ^ 2 / 2)) : ℝ)‖ ≤ G t) :
    ν.real (Iic x) - (gaussianReal 0 1).real (Iic x) ≤
      √(2 * Real.pi) / (2 * T) + ∫ t in Ioo (0 : ℝ) 1, G t := by
  have hp := Real.pi_pos
  have hγ : Integrable (fun s : ℝ ↦ s) (gaussianReal 0 1) :=
    integrable_id_of_law standardGaussian_isStandardized
  have h1 := measureReal_Iic_add hν hT x
  have h2 := measureReal_Iic_add hγ hT x
  have h3 : 0 ≤ ∫ s, bExc (T / (2 * Real.pi) * (x - s)) ∂ν :=
    integral_nonneg fun s ↦ bExc_nonneg _
  have h4 := integral_bExc_gaussian_le (by positivity : 0 < T / (2 * Real.pi)) x
  have h5 : (√(2 * Real.pi))⁻¹ * (1 / (2 * (T / (2 * Real.pi)))) = √(2 * Real.pi) / (2 * T) := by
    have h6 : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have h7 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    field_simp
    linarith
  have hI1 : IntegrableOn (fun t ↦ ∫ s, bKer T x s t ∂ν) (Ioo 0 1) :=
    (integrable_bKer hν T x).integral_prod_right
  have hI2 : IntegrableOn (fun t ↦ ∫ s, bKer T x s t ∂(gaussianReal 0 1)) (Ioo 0 1) :=
    (integrable_bKer hγ T x).integral_prod_right
  have h6 : (∫ t in Ioo (0 : ℝ) 1, ∫ s, bKer T x s t ∂ν) -
      ∫ t in Ioo (0 : ℝ) 1, ∫ s, bKer T x s t ∂(gaussianReal 0 1) ≤
        ∫ t in Ioo (0 : ℝ) 1, G t := by
    rw [← integral_sub hI1 hI2]
    refine setIntegral_mono_on (hI1.sub hI2) hG measurableSet_Ioo fun t ht ↦ ?_
    refine le_trans ?_ (hle t ht)
    change (∫ s, bKer T x s t ∂ν) - (∫ s, bKer T x s t ∂(gaussianReal 0 1)) ≤ _
    rw [integral_bKer, integral_bKer]
    have h8 : ‖cexp ((T * t * x : ℝ) * I) * charFun ν (-(T * t)) -
        cexp ((T * t * x : ℝ) * I) * charFun (gaussianReal 0 1) (-(T * t))‖ ≤
        ‖charFun ν (T * t) - (Real.exp (-((T * t) ^ 2 / 2)) : ℝ)‖ := by
      have h9 : charFun (gaussianReal 0 1) (T * t) = (Real.exp (-((T * t) ^ 2 / 2)) : ℝ) := by
        rw [charFun_gaussianReal]
        push_cast
        congr 1
        simp
      rw [← mul_sub, norm_mul, norm_exp_ofReal_mul_I, one_mul, charFun_neg, charFun_neg,
        ← map_sub, Complex.norm_conj, h9]
    refine le_trans (le_of_eq ?_) (bKer_diff_le ht h8)
    simp only [sub_im, sub_re]
    ring
  linarith

private lemma abs_measureReal_Iic_sub_le (hν : Integrable (fun s ↦ s) ν) {T : ℝ} (hT : 0 < T)
    (x : ℝ) {G : ℝ → ℝ} (hG : IntegrableOn G (Ioo 0 1))
    (hle : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) / (Real.pi * t) * bR t *
      ‖charFun ν (T * t) - (Real.exp (-((T * t) ^ 2 / 2)) : ℝ)‖ ≤ G t) :
    |ν.real (Iic x) - (gaussianReal 0 1).real (Iic x)| ≤
      √(2 * Real.pi) / (2 * T) + ∫ t in Ioo (0 : ℝ) 1, G t := by
  refine abs_le.2 ⟨?_, measureReal_Iic_sub_le hν hT x hG hle⟩
  have hm : Measurable fun s : ℝ ↦ -s := measurable_neg
  have : IsProbabilityMeasure (ν.map fun s ↦ -s) := inferInstance
  have hν' : Integrable (fun s ↦ s) (ν.map fun s ↦ -s) := by
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    exact hν.neg
  have hcf : ∀ u, charFun (ν.map fun s ↦ -s) u = charFun ν (-u) := by
    intro u
    have h := charFun_map_mul (μ := ν) (-1) u
    simpa using h
  have h := measureReal_Iic_sub_le hν' hT (-x) hG fun t ht ↦ by
    rw [hcf, charFun_neg]
    refine le_trans (le_of_eq ?_) (hle t ht)
    congr 1
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, Complex.conj_ofReal]
  have h1 : (ν.map fun s ↦ -s).real (Iic (-x)) = ν.real (Ici x) := by
    rw [map_measureReal_apply hm measurableSet_Iic]
    congr 1
    ext s
    simp
  have h2 : (gaussianReal 0 1).real (Iic (-x)) = 1 - (gaussianReal 0 1).real (Iic x) := by
    have := cdf_gaussianReal_neg x
    simpa [cdf_eq_real] using this
  have h3 : 1 - ν.real (Iic x) ≤ ν.real (Ici x) := by
    rw [← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
    exact measureReal_mono Ioi_subset_Ici_self
  rw [h1, h2] at h
  linarith

end Smoothing

section Grid

/-- Fixed-point scale `2 ^ 40` of the numerical certificate. -/
private def gS : ℕ := 1099511627776

/-- Rounded-up squaring in fixed-point arithmetic. -/
private def gSq (a : ℕ) : ℕ := a * a / gS + 1

/-- Fixed-point upper bound for `exp (-(x / gS))`. -/
private def gExp (x : ℕ) : ℕ :=
  gSq (gSq (gSq (gSq (gSq (gSq
    (gS + min (x / 64) gS * min (x / 64) gS / (2 * gS) + 1 - min (x / 64) gS))))))

/-- Fixed-point upper bound for the normalized remainder on the cell `(a, b, j)`. -/
private def gRem (a b j : ℕ) : ℕ :=
  if a * j < 42000 then
    (160000 * (j + 1) ^ 2 + 3 * b * (j + 1) ^ 3) *
      (gExp ((1000000 - b ^ 2) * (1000000 * j ^ 2) * gS / 3200000000000000) +
        gExp ((1000000 - b ^ 2) * (1000000 * j ^ 2 - 10 * b * (j + 1) ^ 3) * gS /
          3200000000000000)) / 3072000000 + 1
  else
    (gExp ((1000000 * j ^ 2 - 10 * b * (j + 1) ^ 3) * gS / 3200000000) +
      gExp (1000000 * j ^ 2 * gS / 3200000000)) * 40000 / (a * j) + 1

/-- Numerator of the quartic weight at the right end of the cell, in units of `112000`. -/
private def gWt (u : ℕ) : ℕ :=
  10 * 112000 ^ 4 + 10 * u * 112000 ^ 3 + 27 * u ^ 2 * 112000 ^ 2 + 16 * u ^ 4 -
    31 * u ^ 3 * 112000

/-- Fixed-point upper bound for the weighted remainder on the cell `(a, b, j)`. -/
private def gCell (a b j : ℕ) : ℕ :=
  if 112000 ≤ a * j then 0 else
    (112000 - a * j) * gWt (min (b * (j + 1)) 112000) * gRem a b j / (10 * 112000 ^ 5) + 1

/-- Sum of the first `n` cell bounds. -/
private def gSum (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => gSum a b j + gCell a b j

/-- The numerical certificate for the strip `a / 1000 ≤ ℓ ≤ b / 1000`. -/
private def gCheck (a b : ℕ) : Bool := 10 * gSum a b (112000 / a + 1) ≤ 399 * gS

private lemma gCheck_all : (gCheck 150 165 && gCheck 165 180 && gCheck 180 200 &&
    gCheck 200 231 && gCheck 231 266 && gCheck 266 303 &&
    gCheck 303 340 && gCheck 340 376 && gCheck 376 411 && gCheck 411 445 && gCheck 445 479 &&
    gCheck 479 512 && gCheck 512 545 && gCheck 545 579 && gCheck 579 614 && gCheck 614 651 &&
    gCheck 651 690 && gCheck 690 710) = true := by
  decide +kernel

private lemma exists_gCheck {l : ℝ} (h0 : 3 / 20 ≤ l) (h1 : l ≤ 71 / 100) :
    ∃ a b : ℕ, 0 < a ∧ b ≤ 1000 ∧ (a : ℝ) / 1000 ≤ l ∧ l ≤ (b : ℝ) / 1000 ∧ gCheck a b = true := by
  have h := gCheck_all
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩,
    c15⟩, c16⟩, c17⟩, c18⟩ := h
  rcases le_total l (165 / 1000) with h2 | h2
  · exact ⟨150, 165, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c1⟩
  rcases le_total l (180 / 1000) with h3 | h3
  · exact ⟨165, 180, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c2⟩
  rcases le_total l (200 / 1000) with h4 | h4
  · exact ⟨180, 200, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c3⟩
  rcases le_total l (231 / 1000) with h5 | h5
  · exact ⟨200, 231, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c4⟩
  rcases le_total l (266 / 1000) with h6 | h6
  · exact ⟨231, 266, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c5⟩
  rcases le_total l (303 / 1000) with h7 | h7
  · exact ⟨266, 303, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c6⟩
  rcases le_total l (340 / 1000) with h8 | h8
  · exact ⟨303, 340, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c7⟩
  rcases le_total l (376 / 1000) with h9 | h9
  · exact ⟨340, 376, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c8⟩
  rcases le_total l (411 / 1000) with h10 | h10
  · exact ⟨376, 411, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c9⟩
  rcases le_total l (445 / 1000) with h11 | h11
  · exact ⟨411, 445, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c10⟩
  rcases le_total l (479 / 1000) with h12 | h12
  · exact ⟨445, 479, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c11⟩
  rcases le_total l (512 / 1000) with h13 | h13
  · exact ⟨479, 512, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c12⟩
  rcases le_total l (545 / 1000) with h14 | h14
  · exact ⟨512, 545, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c13⟩
  rcases le_total l (579 / 1000) with h15 | h15
  · exact ⟨545, 579, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c14⟩
  rcases le_total l (614 / 1000) with h16 | h16
  · exact ⟨579, 614, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c15⟩
  rcases le_total l (651 / 1000) with h17 | h17
  · exact ⟨614, 651, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c16⟩
  rcases le_total l (690 / 1000) with h18 | h18
  · exact ⟨651, 690, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c17⟩
  exact ⟨690, 710, by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith, c18⟩

private lemma div_le_natDiv_add_one (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have := (Nat.lt_mul_div_succ a hb).le
  rw [mul_comm] at this
  exact_mod_cast this

private lemma sub_le_natSub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  have h : a ≤ (a - b) + b := by omega
  have h' : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast h
  linarith

private lemma gS_pos : (0 : ℝ) < gS := by norm_num [gS]

private lemma sq_le_gSq {e : ℝ} {a : ℕ} (he : 0 ≤ e) (h : e ≤ (a : ℝ) / gS) :
    e ^ 2 ≤ (gSq a : ℝ) / gS := by
  have hS := gS_pos
  have h1 := div_le_natDiv_add_one (a * a) (b := gS) (by norm_num [gS])
  have h2 := pow_le_pow_left₀ he h 2
  refine h2.trans ?_
  rw [div_pow, sq (gS : ℝ), ← div_div]
  refine div_le_div_of_nonneg_right ?_ hS.le
  push_cast at h1
  rw [sq]
  unfold gSq
  exact_mod_cast h1

private lemma exp_neg_le_gExp {x : ℕ} {r : ℝ} (h : (x : ℝ) / gS ≤ r) :
    Real.exp (-r) ≤ (gExp x : ℝ) / gS := by
  have hS := gS_pos
  set z := min (x / 64) gS with hz
  set v : ℝ := (z : ℝ) / gS with hv
  have hv0 : 0 ≤ v := by positivity
  have hzx : (64 : ℝ) * z ≤ x := by
    exact_mod_cast (Nat.mul_le_mul_left 64 (min_le_left _ _)).trans (Nat.mul_div_le x 64)
  have h1 : 64 * v ≤ r := by
    refine le_trans ?_ h
    rw [hv, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hzx hS.le
  have h2 : Real.exp (-v) ≤ ((gS + z * z / (2 * gS) + 1 - z : ℕ) : ℝ) / gS := by
    refine (exp_neg_le_quadratic hv0).trans ?_
    rw [le_div_iff₀ hS]
    have h3 := sub_le_natSub (gS + z * z / (2 * gS) + 1) z
    have h4 := div_le_natDiv_add_one (z * z) (b := 2 * gS) (by norm_num [gS])
    refine le_trans ?_ h3
    have h5 : (1 - v + v ^ 2 / 2) * gS = gS - z + (z * z) / (2 * gS) := by
      rw [hv]
      field_simp
    rw [h5]
    push_cast at h4 ⊢
    linarith
  have h6 := fun {e : ℝ} {a : ℕ} (he : 0 ≤ e) (h : e ≤ (a : ℝ) / gS) ↦ sq_le_gSq he h
  have h7 := h6 (by positivity) (h6 (by positivity) (h6 (by positivity) (h6 (by positivity)
    (h6 (by positivity) (h6 (Real.exp_pos _).le h2)))))
  refine le_trans ?_ h7
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  push_cast
  linarith

/-- The quartic weight is nondecreasing on `[0, 1]`. -/
private lemma quartic_mono {s u : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ u) (h2 : u ≤ 1) :
    1 + s + 27 / 10 * s ^ 2 - 31 / 10 * s ^ 3 + 8 / 5 * s ^ 4 ≤
      1 + u + 27 / 10 * u ^ 2 - 31 / 10 * u ^ 3 + 8 / 5 * u ^ 4 := by
  have key : 0 ≤ 1 + 27 / 10 * (u + s) - 31 / 10 * (u ^ 2 + u * s + s ^ 2) +
      8 / 5 * (u + s) * (u ^ 2 + s ^ 2) := by
    rcases le_total (u + s) 1 with h | h
    · nlinarith [mul_nonneg h0 (h0.trans h1), mul_nonneg (add_nonneg (h0.trans h1) h0)
        (add_nonneg (sq_nonneg u) (sq_nonneg s)), mul_nonneg (add_nonneg (h0.trans h1) h0)
        (sub_nonneg.2 h)]
    · have h3 : 0 ≤ (u + s - 1) * (u - s) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      nlinarith [mul_nonneg (by linarith : 0 ≤ u + s) (sq_nonneg (u + s - 29 / 20)),
        sq_nonneg (u - s)]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) key]

private lemma quartic_le_gWt (u : ℕ) :
    (1 : ℝ) + u / 112000 + 27 / 10 * (u / 112000) ^ 2 - 31 / 10 * (u / 112000) ^ 3 +
      8 / 5 * (u / 112000) ^ 4 ≤ (gWt u : ℝ) / (10 * 112000 ^ 4) := by
  have h := sub_le_natSub
    (10 * 112000 ^ 4 + 10 * u * 112000 ^ 3 + 27 * u ^ 2 * 112000 ^ 2 + 16 * u ^ 4)
    (31 * u ^ 3 * 112000)
  rw [le_div_iff₀ (by positivity)]
  unfold gWt
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring

private lemma le_gRem {a b j : ℕ} {l y g : ℝ} (ha : 0 < a) (hb : b ≤ 1000)
    (hal : (a : ℝ) / 1000 ≤ l) (hlb : l ≤ (b : ℝ) / 1000) (hjy : (j : ℝ) / 40 ≤ y)
    (hyj : y ≤ ((j : ℝ) + 1) / 40) (hy : 0 < y)
    (h1 : g ≤ (y ^ 2 / 6 + l * y ^ 3 / 8) *
      ((Real.exp (-((1 - l ^ 2) * (y ^ 2 / 2))) +
        Real.exp (-((1 - l ^ 2) * max 0 (y ^ 2 / 2 - l * y ^ 3 / 5)))) / 2))
    (h2 : g * (l * y) ≤ Real.exp (-max 0 (y ^ 2 / 2 - l * y ^ 3 / 5)) +
      Real.exp (-(y ^ 2 / 2))) : g ≤ (gRem a b j : ℝ) / gS := by
  have hS := gS_pos
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hal
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hb' : (b : ℝ) ≤ 1000 := by exact_mod_cast hb
  have hy2 : ((j : ℝ) / 40) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hjy 2
  have hy2' : y ^ 2 ≤ (((j : ℝ) + 1) / 40) ^ 2 := pow_le_pow_left₀ hy.le hyj 2
  have hy3' : y ^ 3 ≤ (((j : ℝ) + 1) / 40) ^ 3 := pow_le_pow_left₀ hy.le hyj 3
  have hly3 : l * y ^ 3 ≤ (b : ℝ) / 1000 * (((j : ℝ) + 1) / 40) ^ 3 := by gcongr
  have hl2 : l ^ 2 ≤ ((b : ℝ) / 1000) ^ 2 := pow_le_pow_left₀ hl.le hlb 2
  -- lower bounds of the exponents
  have e3 : ((1000000 * j ^ 2 : ℕ) : ℝ) / 3200000000 ≤ y ^ 2 / 2 := by
    push_cast
    nlinarith
  have e2 : ((1000000 * j ^ 2 - 10 * b * (j + 1) ^ 3 : ℕ) : ℝ) / 3200000000 ≤
      max 0 (y ^ 2 / 2 - l * y ^ 3 / 5) := by
    rcases le_total (10 * b * (j + 1) ^ 3) (1000000 * j ^ 2) with h | h
    · refine le_max_of_le_right ?_
      rw [Nat.cast_sub h]
      push_cast
      nlinarith
    · rw [Nat.sub_eq_zero_of_le h]
      simp
  have hq : ((1000000 - b ^ 2 : ℕ) : ℝ) / 1000000 ≤ 1 - l ^ 2 := by
    have : b ^ 2 ≤ 1000000 := by nlinarith
    rw [Nat.cast_sub this]
    push_cast
    nlinarith
  have hq0 : (0 : ℝ) ≤ ((1000000 - b ^ 2 : ℕ) : ℝ) / 1000000 := by positivity
  have hfl : ∀ (N D : ℕ) (r : ℝ), (N : ℝ) / D ≤ r →
      ((N * gS / D : ℕ) : ℝ) / gS ≤ r := by
    intro N D r h
    refine le_trans ?_ h
    rw [div_le_iff₀ hS]
    refine (Nat.cast_div_le).trans (le_of_eq ?_)
    push_cast
    ring
  have hprod : ∀ (N : ℕ) (r : ℝ), (N : ℝ) / 3200000000 ≤ r →
      (((1000000 - b ^ 2) * N : ℕ) : ℝ) / (3200000000000000 : ℕ) ≤ (1 - l ^ 2) * r := by
    intro N r h
    have h3 := mul_le_mul hq h (by positivity) (hq0.trans hq)
    refine le_trans (le_of_eq ?_) h3
    push_cast
    ring
  unfold gRem
  split_ifs with hc
  · have E1 := exp_neg_le_gExp (hfl _ _ _ (hprod _ _ e3))
    have E2 := exp_neg_le_gExp (hfl _ _ _ (hprod _ _ e2))
    set A := gExp ((1000000 - b ^ 2) * (1000000 * j ^ 2) * gS / 3200000000000000)
    set B := gExp ((1000000 - b ^ 2) * (1000000 * j ^ 2 - 10 * b * (j + 1) ^ 3) * gS /
      3200000000000000)
    have h3 := div_le_natDiv_add_one
      ((160000 * (j + 1) ^ 2 + 3 * b * (j + 1) ^ 3) * (A + B)) (b := 3072000000) (by norm_num)
    rw [le_div_iff₀ hS]
    refine le_trans ?_ h3
    have h4 : y ^ 2 / 6 + l * y ^ 3 / 8 ≤
        (((j : ℝ) + 1) / 40) ^ 2 / 6 + (b : ℝ) / 1000 * (((j : ℝ) + 1) / 40) ^ 3 / 8 := by
      linarith
    have h5 : g ≤ ((((j : ℝ) + 1) / 40) ^ 2 / 6 +
        (b : ℝ) / 1000 * (((j : ℝ) + 1) / 40) ^ 3 / 8) * (((A : ℝ) / gS + (B : ℝ) / gS) / 2) := by
      refine h1.trans (mul_le_mul h4 (by linarith) (by positivity) (by positivity))
    refine (mul_le_mul_of_nonneg_right h5 hS.le).trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  · have E1 := exp_neg_le_gExp (hfl _ 3200000000 _ (by exact_mod_cast e2))
    have E2 := exp_neg_le_gExp (hfl _ 3200000000 _ (by exact_mod_cast e3))
    set A := gExp ((1000000 * j ^ 2 - 10 * b * (j + 1) ^ 3) * gS / 3200000000)
    set B := gExp (1000000 * j ^ 2 * gS / 3200000000)
    have haj : 0 < a * j := by omega
    have haj' : (0 : ℝ) < a * j := by exact_mod_cast haj
    have h3 := div_le_natDiv_add_one ((A + B) * 40000) (b := a * j) haj
    rw [le_div_iff₀ hS]
    refine le_trans ?_ h3
    have h4 : (a : ℝ) * j / 40000 ≤ l * y := by
      have := mul_le_mul hal hjy (by positivity) hl.le
      refine le_trans (le_of_eq ?_) this
      ring
    have h5 : g ≤ ((A : ℝ) / gS + (B : ℝ) / gS) / (a * j / 40000) := by
      have h6 : g ≤ ((A : ℝ) / gS + (B : ℝ) / gS) / (l * y) := by
        rw [le_div_iff₀ (by positivity)]
        exact h2.trans (add_le_add E1 E2)
      exact h6.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h4)
    refine (mul_le_mul_of_nonneg_right h5 hS.le).trans (le_of_eq ?_)
    push_cast
    field_simp

private lemma le_gCell {a b j : ℕ} {l y g : ℝ} (ha : 0 < a)
    (hal : (a : ℝ) / 1000 ≤ l) (hlb : l ≤ (b : ℝ) / 1000) (hjy : (j : ℝ) / 40 ≤ y)
    (hyj : y ≤ ((j : ℝ) + 1) / 40) (hy : 0 < y) (hly : 5 / 14 * (l * y) < 1) (hg0 : 0 ≤ g)
    (hg : g ≤ (gRem a b j : ℝ) / gS) :
    (1 - 5 / 14 * (l * y)) * (1 + 5 / 14 * (l * y) + 27 / 10 * (5 / 14 * (l * y)) ^ 2 -
      31 / 10 * (5 / 14 * (l * y)) ^ 3 + 8 / 5 * (5 / 14 * (l * y)) ^ 4) * g ≤
      (gCell a b j : ℝ) / gS := by
  have hS := gS_pos
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hal
  set s := 5 / 14 * (l * y) with hs
  have hs0 : 0 < s := by positivity
  have h1 : (a : ℝ) * j / 112000 ≤ s := by
    have := mul_le_mul hal hjy (by positivity) hl.le
    rw [hs]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 5 / 14))
    ring
  have h2 : s ≤ ((min (b * (j + 1)) 112000 : ℕ) : ℝ) / 112000 := by
    rw [Nat.cast_min, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 112000)]
    refine le_min ?_ (by push_cast; norm_num; exact hly.le)
    have := mul_le_mul hlb hyj hy.le (by positivity)
    rw [hs]
    refine (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 5 / 14)).trans (le_of_eq ?_)
    push_cast
    ring
  have haj : a * j < 112000 := by
    have h3 : (a : ℝ) * j < 112000 := by
      have := h1.trans_lt hly
      rwa [div_lt_one (by norm_num)] at this
    exact_mod_cast h3
  unfold gCell
  rw [ite_eq_right (not_le.2 haj)]
  set u := min (b * (j + 1)) 112000 with hu
  have hu1 : (u : ℝ) / 112000 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact_mod_cast min_le_right _ _
  have h3 := (quartic_mono hs0.le h2 hu1).trans (quartic_le_gWt u)
  have h4 := div_le_natDiv_add_one ((112000 - a * j) * gWt u * gRem a b j)
    (b := 10 * 112000 ^ 5) (by norm_num)
  rw [le_div_iff₀ hS]
  refine le_trans ?_ h4
  have h5 : 1 - s ≤ ((112000 - a * j : ℕ) : ℝ) / 112000 := by
    rw [Nat.cast_sub haj.le]
    push_cast
    linarith [h1]
  have h6 : (1 - s) * (1 + s + 27 / 10 * s ^ 2 - 31 / 10 * s ^ 3 + 8 / 5 * s ^ 4) * g ≤
      ((112000 - a * j : ℕ) : ℝ) / 112000 * ((gWt u : ℝ) / (10 * 112000 ^ 4)) *
        ((gRem a b j : ℝ) / gS) := by
    refine mul_le_mul (mul_le_mul_of_nonneg h5 h3 (by linarith) (by positivity)) hg hg0
      (by positivity)
  refine (mul_le_mul_of_nonneg_right h6 hS.le).trans (le_of_eq ?_)
  push_cast
  field_simp
  ring

private lemma gSum_eq (a b n : ℕ) : gSum a b n = ∑ j ∈ Finset.range n, gCell a b j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih, gSum]

end Grid

section Step

open Set

private lemma integrable_floor_comp (k : ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (fun v : ℝ ↦ k ⌊v⌋₊) volume 0 n ∧
      ∫ v in (0 : ℝ)..n, k ⌊v⌋₊ = ∑ j ∈ Finset.range n, k j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : (n : ℝ) ≤ (n + 1 : ℕ) := by push_cast; linarith
    have hcongr : ∀ v ∈ Ioo (n : ℝ) (n + 1 : ℕ), k ⌊v⌋₊ = k n := by
      intro v hv
      rw [(Nat.floor_eq_iff (n.cast_nonneg.trans hv.1.le)).2 ⟨hv.1.le, by
        have := hv.2; push_cast at this; exact this⟩]
    have hi : IntervalIntegrable (fun v : ℝ ↦ k ⌊v⌋₊) volume n (n + 1 : ℕ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
      exact (integrableOn_const (by simp)).congr_fun (fun v hv ↦ (hcongr v hv).symm)
        measurableSet_Ioo
    refine ⟨ih.1.trans hi, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hi, ih.2, Finset.sum_range_succ,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr]
    simp

private lemma integral_floor_scale_le {k : ℕ → ℝ} (hk : ∀ j, 0 ≤ k j) {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : R ≤ n) :
    IntegrableOn (fun t : ℝ ↦ k ⌊R * t⌋₊) (Ioo 0 1) ∧
      ∫ t in Ioo (0 : ℝ) 1, k ⌊R * t⌋₊ ≤ (∑ j ∈ Finset.range n, k j) / R := by
  obtain ⟨h1, h2⟩ := integrable_floor_comp k n
  have hsub : uIcc (0 : ℝ) R ⊆ uIcc (0 : ℝ) n := by
    rw [uIcc_of_le hR.le, uIcc_of_le (hR.le.trans hn)]
    exact Icc_subset_Icc_right hn
  have h3 : IntervalIntegrable (fun v : ℝ ↦ k ⌊v⌋₊) volume 0 R := h1.mono_set hsub
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h4 := h3.comp_mul_left (c := R)
    simpa [hR.ne'] using h4
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left (fun v : ℝ ↦ k ⌊v⌋₊) hR.ne', mul_zero, mul_one,
      smul_eq_mul, inv_mul_eq_div, ← h2]
    refine div_le_div_of_nonneg_right ?_ hR.le
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le (hR.le.trans hn)]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun v ↦ hk _)
      (Filter.Eventually.of_forall fun v hv ↦ Ioc_subset_Ioc_right hn hv)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (hR.le.trans hn)] at h1

end Step

section Remainder

variable {μ : Measure ℝ}

private lemma integral_cubic (hμ : IsStandardizedLaw μ) (a b c d e f : ℝ) :
    Integrable (fun x ↦ a + b * x + c * x ^ 2 + d * |x| + e * (x * |x|) + f * |x| ^ 3) μ ∧
      ∫ x, (a + b * x + c * x ^ 2 + d * |x| + e * (x * |x|) + f * |x| ^ 3) ∂μ =
        a + c + d * ∫ x, |x| ∂μ + e * ∫ x, x * |x| ∂μ + f * thirdMoment μ := by
  have := hμ.probability
  have i0 : Integrable (fun _ : ℝ ↦ a) μ := integrable_const _
  have i1 := (integrable_id_of_law hμ).const_mul b
  have i2 := (integrable_sq_of_law hμ).const_mul c
  have i3 := (integrable_abs_of_law hμ).const_mul d
  have i4 : Integrable (fun x : ℝ ↦ e * (x * |x|)) μ := by
    refine ((integrable_sq_of_law hμ).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)).const_mul e
    rw [Real.norm_eq_abs, abs_mul, abs_abs, ← sq, sq_abs]
  have i5 := (thirdMoment_integrable hμ).const_mul f
  have j1 : Integrable (fun x ↦ a + b * x) μ := i0.add i1
  have j2 : Integrable (fun x ↦ a + b * x + c * x ^ 2) μ := j1.add i2
  have j3 : Integrable (fun x ↦ a + b * x + c * x ^ 2 + d * |x|) μ := j2.add i3
  have j4 : Integrable (fun x ↦ a + b * x + c * x ^ 2 + d * |x| + e * (x * |x|)) μ := j3.add i4
  have e1 : ∫ x, b * x ∂μ = 0 := by rw [integral_const_mul, hμ.mean_zero, mul_zero]
  refine ⟨j4.add i5, ?_⟩
  rw [integral_add j4 i5, integral_add j3 i4, integral_add j2 i3, integral_add j1 i2,
    integral_add i0 i1, e1]
  simp only [integral_const_mul, integral_sq_of_law hμ, integral_const, probReal_univ,
    thirdMoment, smul_eq_mul]
  ring

open Complex in
private lemma norm_charFun_le_exp (hμ : IsStandardizedLaw μ) {u : ℝ} (hu : 0 ≤ u) :
    ‖charFun μ u‖ ≤ Real.exp (-(u ^ 2 / 2 - thirdMoment μ * u ^ 3 / 5)) := by
  have := hμ.probability
  have ic : Integrable (fun x : ℝ ↦ Real.cos (u * x)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ Real.abs_cos_le_one _)
  have is : Integrable (fun x : ℝ ↦ Real.sin (u * x)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ Real.abs_sin_le_one _)
  have hm1 := integral_abs_le_one hμ
  have hβ := one_le_thirdMoment hμ
  have hf : charFun μ u =
      ((∫ x, Real.cos (u * x) ∂μ : ℝ) : ℂ) + ((∫ x, Real.sin (u * x) ∂μ : ℝ) : ℂ) * I := by
    have h : ∀ x : ℝ, cexp (u * x * I) =
        ((Real.cos (u * x) : ℝ) : ℂ) + ((Real.sin (u * x) : ℝ) : ℂ) * I := by
      intro x
      rw [exp_mul_I]
      push_cast
      rfl
    rw [charFun_apply_real]
    simp_rw [h]
    rw [integral_add ic.ofReal (is.ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
  have hin : ∀ y, (∫ x, Real.cos (u * x) ∂μ) * Real.cos (u * y) +
      (∫ x, Real.sin (u * x) ∂μ) * Real.sin (u * y) ≤
      (1 - u ^ 2 / 2 + u ^ 3 / 10 * thirdMoment μ) +
        (-(u ^ 3 / 5 * ∫ x, x * |x| ∂μ)) * y +
        (-(u ^ 2 / 2) + u ^ 3 / 10 * ∫ x, |x| ∂μ) * y ^ 2 + u ^ 3 / 10 * |y| +
        0 * (y * |y|) + u ^ 3 / 10 * |y| ^ 3 := by
    intro y
    obtain ⟨h1, h2⟩ := integral_cubic hμ (1 - u ^ 2 / 2 * y ^ 2 + u ^ 3 / 10 * |y| ^ 3)
      (u ^ 2 * y - u ^ 3 / 5 * (y * |y|)) (-(u ^ 2 / 2) + u ^ 3 / 10 * |y|)
      (u ^ 3 / 10 * y ^ 2) (-(u ^ 3 / 5 * y)) (u ^ 3 / 10)
    have h3 := integral_mono ((ic.mul_const (Real.cos (u * y))).add
      (is.mul_const (Real.sin (u * y)))) h1 fun x ↦
        (cos_sub_le_poly hu x y).trans (le_of_eq (by ring))
    simp only [Pi.add_apply] at h3
    rw [h2, integral_add (ic.mul_const _) (is.mul_const _), integral_mul_const,
      integral_mul_const] at h3
    linarith
  obtain ⟨h1, h2⟩ := integral_cubic hμ (1 - u ^ 2 / 2 + u ^ 3 / 10 * thirdMoment μ)
    (-(u ^ 3 / 5 * ∫ x, x * |x| ∂μ)) (-(u ^ 2 / 2) + u ^ 3 / 10 * ∫ x, |x| ∂μ)
    (u ^ 3 / 10) 0 (u ^ 3 / 10)
  have h3 := integral_mono ((ic.const_mul (∫ x, Real.cos (u * x) ∂μ)).add
    (is.const_mul (∫ x, Real.sin (u * x) ∂μ))) h1 hin
  simp only [Pi.add_apply] at h3
  rw [h2, integral_add (ic.const_mul _) (is.const_mul _), integral_const_mul,
    integral_const_mul] at h3
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  have h4 : ‖charFun μ u‖ ^ 2 = (∫ x, Real.cos (u * x) ∂μ) * (∫ x, Real.cos (u * x) ∂μ) +
      (∫ x, Real.sin (u * x) ∂μ) * ∫ x, Real.sin (u * x) ∂μ := by
    rw [hf, Complex.sq_norm, normSq_apply]
    simp
  rw [h4, ← Real.exp_nat_mul]
  have h5 : u ^ 3 * ∫ x, |x| ∂μ ≤ u ^ 3 * thirdMoment μ :=
    mul_le_mul_of_nonneg_left (hm1.trans hβ) (by positivity)
  have h6 := Real.add_one_le_exp (((2 : ℕ) : ℝ) * -(u ^ 2 / 2 - thirdMoment μ * u ^ 3 / 5))
  refine le_trans ?_ h6
  push_cast
  linarith

private lemma norm_pow_sub_pow_le_average {a b : ℂ} {A B : ℝ} (hA : ‖a‖ ≤ A) (hB : ‖b‖ ≤ B)
    (m : ℕ) :
    ‖a ^ (m + 1) - b ^ (m + 1)‖ ≤ (m + 1) * ‖a - b‖ * ((A ^ m + B ^ m) / 2) := by
  have hA0 := (norm_nonneg a).trans hA
  have hB0 := (norm_nonneg b).trans hB
  have h1 : ‖∑ i ∈ Finset.range (m + 1), a ^ i * b ^ (m + 1 - 1 - i)‖ ≤
      ∑ i ∈ Finset.range (m + 1), A ^ i * B ^ (m - i) := by
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [norm_mul, norm_pow, norm_pow, Nat.add_sub_cancel]
    gcongr
  have h2 : ∑ i ∈ Finset.range (m + 1), A ^ (m - i) * B ^ i =
      ∑ i ∈ Finset.range (m + 1), A ^ i * B ^ (m - i) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  have h3 : ∑ i ∈ Finset.range (m + 1), (A ^ i * B ^ (m - i) + A ^ (m - i) * B ^ i) ≤
      (m + 1) * (A ^ m + B ^ m) := by
    refine (Finset.sum_le_card_nsmul _ _ (A ^ m + B ^ m) fun i hi ↦ ?_).trans
      (le_of_eq (by rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring))
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e1 : A ^ m = A ^ i * A ^ (m - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    have e2 : B ^ m = B ^ i * B ^ (m - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
    have h4 : 0 ≤ (A ^ i - B ^ i) * (A ^ (m - i) - B ^ (m - i)) := by
      rcases le_total A B with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hA0 h _))
          (sub_nonpos.2 (pow_le_pow_left₀ hA0 h _))
      · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hB0 h _))
          (sub_nonneg.2 (pow_le_pow_left₀ hB0 h _))
    rw [e1, e2]
    linarith
  rw [Finset.sum_add_distrib, h2] at h3
  rw [← geom_sum₂_mul, norm_mul]
  calc _ ≤ (m + 1) * (A ^ m + B ^ m) / 2 * ‖a - b‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = _ := by ring

private lemma charFun_normalizedLaw (hμ : IsStandardizedLaw μ) (n : ℕ+) (y : ℝ) :
    charFun (normalizedLaw μ n) y = charFun μ (y / √(n.1 : ℝ)) ^ n.1 := by
  have := iidLaw_probability hμ
  have h := charFun_inv_sqrt_mul_sum (iidLaw_independent hμ)
    (fun i ↦ (iidLaw_identDistrib hμ i).trans (iidLaw_identDistrib hμ 0).symm) (n := n.1) (t := y)
  rw [iidLaw_map_eval hμ 0] at h
  have e : normalizedSum n = fun ω ↦ (√(n.1 : ℝ))⁻¹ * ∑ k ∈ Finset.range n.1, ω k := by
    funext ω
    rw [normalizedSum, div_eq_inv_mul]
  rw [normalizedLaw, e, h, div_eq_inv_mul]

private lemma norm_charFun_normalizedLaw_sub_le (hμ : IsStandardizedLaw μ) (n : ℕ+) {l y : ℝ}
    (hl : l = thirdMoment μ / √(n.1 : ℝ)) (hy : 0 < y) :
    ‖charFun (normalizedLaw μ n) y - (Real.exp (-(y ^ 2 / 2)) : ℝ)‖ ≤
        l * y * ((y ^ 2 / 6 + l * y ^ 3 / 8) * ((Real.exp (-((1 - l ^ 2) * (y ^ 2 / 2))) +
          Real.exp (-((1 - l ^ 2) * max 0 (y ^ 2 / 2 - l * y ^ 3 / 5)))) / 2)) ∧
      ‖charFun (normalizedLaw μ n) y - (Real.exp (-(y ^ 2 / 2)) : ℝ)‖ ≤
        Real.exp (-max 0 (y ^ 2 / 2 - l * y ^ 3 / 5)) + Real.exp (-(y ^ 2 / 2)) := by
  have := hμ.probability
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n.1 = m + 1 := ⟨n.1 - 1, (Nat.succ_pred_eq_of_pos n.2).symm⟩
  have hN : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have hr : 0 < √(n.1 : ℝ) := Real.sqrt_pos.2 hN
  have hr2 : √(n.1 : ℝ) ^ 2 = n.1 := Real.sq_sqrt hN.le
  have hβ := one_le_thirdMoment hμ
  rw [charFun_normalizedLaw hμ]
  have hu : 0 < y / √(n.1 : ℝ) := by positivity
  have h1 := norm_charFun_le_exp hμ hu.le
  have h2 := norm_charFun_sub_quadratic_le hμ hu.le
  have h0 := norm_charFun_le_one (μ := μ) (y / √(n.1 : ℝ))
  have hyu : y = √(n.1 : ℝ) * (y / √(n.1 : ℝ)) := by field_simp
  have hβl : thirdMoment μ = l * √(n.1 : ℝ) := by rw [hl]; field_simp
  rw [hβl] at h1 h2 hβ
  have hm' : √(n.1 : ℝ) ^ 2 = m + 1 := by rw [hr2, hm]; push_cast; ring
  generalize √(n.1 : ℝ) = r at *
  generalize y / r = u at *
  generalize charFun μ u = f at *
  rw [hm]
  subst hyu
  have hl0 : 0 < l := by
    by_contra h
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) hr.le]
  have hlr : 1 ≤ l ^ 2 * r ^ 2 := by
    rw [← mul_pow]
    exact one_le_pow₀ hβ
  set E := max 0 (u ^ 2 / 2 - l * r * u ^ 3 / 5) with hE
  have hE0 : 0 ≤ E := le_max_left _ _
  have hfE : ‖f‖ ≤ Real.exp (-E) := by
    rcases le_total 0 (u ^ 2 / 2 - l * r * u ^ 3 / 5) with h | h
    · rwa [hE, max_eq_right h]
    · rwa [hE, max_eq_left h, neg_zero, Real.exp_zero]
  have hNE : max 0 ((r * u) ^ 2 / 2 - l * (r * u) ^ 3 / 5) = (m + 1) * E := by
    rw [hE, ← hm', mul_max_of_nonneg _ _ (by positivity), mul_zero]
    congr 1
    ring
  have hNF : (r * u) ^ 2 / 2 = (m + 1) * (u ^ 2 / 2) := by rw [← hm']; ring
  have hexp : ∀ (k : ℕ) (z : ℝ), Real.exp (-z) ^ k = Real.exp (-(k * z)) := by
    intro k z
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hb : ((Real.exp (-((r * u) ^ 2 / 2)) : ℝ) : ℂ) =
      ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) ^ (m + 1) := by
    rw [← Complex.ofReal_pow, hexp, hNF]
    push_cast
    rfl
  have hbB : ‖((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ Real.exp (-(u ^ 2 / 2)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hb]
  constructor
  · refine (norm_pow_sub_pow_le_average hfE hbB m).trans ?_
    have hab : ‖f - ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ l * r * u ^ 3 / 6 + u ^ 4 / 8 := by
      refine (norm_sub_le_norm_sub_add_norm_sub f ((1 - u ^ 2 / 2 : ℝ) : ℂ) _).trans
        (add_le_add h2 ?_)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h3 := exp_neg_le_quadratic (v := u ^ 2 / 2) (by positivity)
      have h4 := Real.add_one_le_exp (-(u ^ 2 / 2))
      constructor
      · nlinarith
      · have : 0 ≤ u ^ 4 := by positivity
        linarith
    have h5 : (m + 1) * ‖f - ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
        l * (r * u) * ((r * u) ^ 2 / 6 + l * (r * u) ^ 3 / 8) := by
      refine (mul_le_mul_of_nonneg_left hab (by positivity)).trans ?_
      rw [← hm']
      have := mul_le_mul_of_nonneg_right hlr (by positivity : 0 ≤ r ^ 2 * u ^ 4 / 8)
      linarith
    have h6 : (1 - l ^ 2) * (m + 1) ≤ m := by
      have : (m : ℝ) = r ^ 2 - 1 := by linarith
      rw [this]
      linarith
    have h7 : Real.exp (-E) ^ m ≤
        Real.exp (-((1 - l ^ 2) * max 0 ((r * u) ^ 2 / 2 - l * (r * u) ^ 3 / 5))) := by
      rw [hexp, hNE, ← mul_assoc]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h6 hE0))
    have h8 : Real.exp (-(u ^ 2 / 2)) ^ m ≤ Real.exp (-((1 - l ^ 2) * ((r * u) ^ 2 / 2))) := by
      rw [hexp, hNF, ← mul_assoc]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h6 (by positivity)))
    rw [← mul_assoc]
    exact mul_le_mul h5 (by linarith) (by positivity) (by positivity)
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_pow, hNE]
      refine (pow_le_pow_left₀ (norm_nonneg _) hfE _).trans (le_of_eq ?_)
      rw [hexp]
      push_cast
      rfl
    · rw [norm_pow, hNF]
      refine (pow_le_pow_left₀ (norm_nonneg _) hbB _).trans (le_of_eq ?_)
      rw [hexp]
      push_cast
      rfl

end Remainder

section Moments

open Set

variable {μ : Measure ℝ}

private lemma moments_normalizedLaw (hμ : IsStandardizedLaw μ) (n : ℕ+) :
    Integrable (fun s ↦ s) (normalizedLaw μ n) ∧ Integrable (fun s ↦ s ^ 2) (normalizedLaw μ n) ∧
      ∫ s, s ∂normalizedLaw μ n = 0 ∧ ∫ s, s ^ 2 ∂normalizedLaw μ n = 1 := by
  have := iidLaw_probability hμ
  have hN : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have hX : ∀ i : ℕ, MemLp (fun ω : ℕ → ℝ ↦ ω i) 2 (iidLaw μ) := fun i ↦
    (iidLaw_identDistrib hμ i).memLp_iff.2 (memLp_two_of_law hμ)
  have hm := (normalizedSum_measurable n).aemeasurable (μ := iidLaw μ)
  have e : normalizedSum n = fun ω ↦ (√(n.1 : ℝ))⁻¹ * ∑ i ∈ Finset.range n.1, ω i := by
    funext ω
    rw [normalizedSum, div_eq_inv_mul]
  have hS : MemLp (normalizedSum n) 2 (iidLaw μ) := by
    rw [e]
    exact (memLp_finsetSum (Finset.range n.1) fun i _ ↦ hX i).const_mul _
  have hmean : ∫ ω, normalizedSum n ω ∂iidLaw μ = 0 := by
    rw [e, integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX i).integrable (by norm_num),
      Finset.sum_eq_zero fun i _ ↦ (iidLaw_identDistrib hμ i).integral_eq.trans hμ.mean_zero,
      mul_zero]
  have hvar : variance (normalizedSum n) (iidLaw μ) = 1 := by
    have h1 : (fun ω : ℕ → ℝ ↦ ∑ i ∈ Finset.range n.1, ω i) =
        ∑ i ∈ Finset.range n.1, fun ω : ℕ → ℝ ↦ ω i := by
      funext ω
      simp
    rw [e, variance_const_mul, h1, IndepFun.variance_sum (fun i _ ↦ hX i)
      fun i _ j _ hij ↦ (iidLaw_independent hμ).indepFun hij,
      Finset.sum_congr rfl fun i _ ↦ (iidLaw_identDistrib hμ i).variance_eq.trans hμ.variance_one]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_pow,
      Real.sq_sqrt hN.le]
    exact inv_mul_cancel₀ hN.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normalizedLaw, integrable_map_measure (by fun_prop) hm]
    exact hS.integrable (by norm_num)
  · rw [normalizedLaw, integrable_map_measure (by fun_prop) hm]
    exact hS.integrable_sq
  · rw [normalizedLaw, integral_map hm (by fun_prop), hmean]
  · rw [normalizedLaw, integral_map hm (by fun_prop)]
    rw [variance_eq_integral hm, hmean] at hvar
    simpa using hvar

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private lemma real_halfLine_le (h1 : Integrable (fun s ↦ s) ν) (h2 : Integrable (fun s ↦ s ^ 2) ν)
    (m1 : ∫ s, s ∂ν = 0) (m2 : ∫ s, s ^ 2 ∂ν = 1) {e : ℝ} (he : e ^ 2 = 1) (u : ℝ) (hu : 0 ≤ u) :
    ν.real {s | e * s ≤ -u} ≤ 1 / (1 + u ^ 2) := by
  have hm : MeasurableSet {s : ℝ | e * s ≤ -u} := measurableSet_le (by fun_prop) (by fun_prop)
  have hc : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const _
  have hj : Integrable (fun s ↦ 1 - 2 * u * e * s) ν := hc.sub (h1.const_mul _)
  have hi : Integrable (fun s ↦ 1 - 2 * u * e * s + u ^ 2 * s ^ 2) ν := hj.add (h2.const_mul _)
  have hI : ∫ s, (1 - 2 * u * e * s + u ^ 2 * s ^ 2) ∂ν = 1 + u ^ 2 := by
    rw [integral_add hj (h2.const_mul _), integral_sub hc (h1.const_mul _), integral_const_mul,
      integral_const_mul, m1, m2]
    simp
  have hu2 : 0 < 1 + u ^ 2 := by positivity
  have h := integral_mono ((integrable_const (1 : ℝ)).indicator hm)
    (hi.const_mul ((1 + u ^ 2)⁻¹ ^ 2)) fun s ↦ ?_
  · rw [show (fun _ : ℝ ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one hm, integral_const_mul,
      hI] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  · have h3 : 1 - 2 * u * e * s + u ^ 2 * s ^ 2 = (1 - u * (e * s)) ^ 2 := by
      linear_combination (-(u ^ 2 * s ^ 2)) * he
    simp only [h3]
    by_cases hs : s ∈ {s : ℝ | e * s ≤ -u}
    · rw [indicator_of_mem hs, ← mul_pow]
      refine one_le_pow₀ ?_
      rw [inv_mul_eq_div, one_le_div hu2]
      have : e * s ≤ -u := hs
      nlinarith
    · rw [indicator_of_notMem hs]
      positivity

private lemma half_sub_le_cdf {u : ℝ} (hu : 0 ≤ u) :
    1 / 2 - 2 / 5 * u ≤ cdf (gaussianReal 0 1) (-u) := by
  have hd := hasDerivAt_stdNormal_cdf
  have h := image_sub_le_mul_sub_of_deriv_le (f := fun y ↦ cdf (gaussianReal 0 1) y) (C := 2 / 5)
    (fun x ↦ (hd x).differentiableAt) (fun x ↦ ?_) (by linarith : -u ≤ 0)
  · simp only [cdf_gaussianReal_zero] at h
    linarith
  · rw [(hd x).deriv, gaussianPDFReal_def]
    have h1 : 5 / 2 ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      push_cast
      linarith [Real.pi_gt_d4]
    have h2 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ (5 / 2)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    have h3 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    calc _ ≤ (5 / 2 : ℝ)⁻¹ * 1 := mul_le_mul h2 h3 (Real.exp_pos _).le (by norm_num)
      _ = 2 / 5 := by norm_num

private lemma abs_real_Iic_sub_le (h1 : Integrable (fun s ↦ s) ν)
    (h2 : Integrable (fun s ↦ s ^ 2) ν) (m1 : ∫ s, s ∂ν = 0) (m2 : ∫ s, s ^ 2 ∂ν = 1) (x : ℝ) :
    |ν.real (Iic x) - (gaussianReal 0 1).real (Iic x)| ≤ 5435 / 10000 := by
  rw [← cdf_eq_real (gaussianReal 0 1)]
  have key : ∀ u : ℝ, 0 ≤ u →
      1 / (1 + u ^ 2) - cdf (gaussianReal 0 1) (-u) ≤ 5435 / 10000 := by
    intro u hu
    have hu2 : 0 < 1 + u ^ 2 := by positivity
    rcases le_total u 2 with h | h
    · have h3 := half_sub_le_cdf hu
      have h4 : 1 / (1 + u ^ 2) ≤ 10435 / 10000 - 2 / 5 * u := by
        rw [div_le_iff₀ hu2]
        nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (u - 2178 / 10000)),
          sq_nonneg (u - 235 / 1000), sq_nonneg (u - 2178 / 10000)]
      linarith
    · have h3 := cdf_nonneg (gaussianReal 0 1) (-u)
      have h4 : 1 / (1 + u ^ 2) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
  have hmono : ∀ {a b : ℝ}, a ≤ b → cdf (gaussianReal 0 1) a ≤ cdf (gaussianReal 0 1) b :=
    fun h ↦ monotone_cdf _ h
  have hz := cdf_gaussianReal_zero
  have hneg := cdf_gaussianReal_neg x
  have hν1 : ν.real (Iic x) ≤ 1 := measureReal_le_one
  have hν0 : 0 ≤ ν.real (Iic x) := measureReal_nonneg
  rw [abs_le]
  rcases le_total x 0 with hx | hx
  · have h3 := real_halfLine_le h1 h2 m1 m2 (e := 1) (by norm_num) (-x) (by linarith)
    have h4 := key (-x) (by linarith)
    have h5 := hmono hx
    simp only [one_mul, neg_neg] at h3 h4
    change ν.real (Iic x) ≤ _ at h3
    constructor <;> linarith
  · have h3 := real_halfLine_le h1 h2 m1 m2 (e := -1) (by norm_num) x hx
    have h4 := key x hx
    have h5 := hmono hx
    have h6 : 1 - ν.real (Iic x) ≤ ν.real {s | -1 * s ≤ -x} := by
      rw [← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
      refine measureReal_mono fun s hs ↦ ?_
      have : x < s := hs
      change -1 * s ≤ -x
      linarith
    constructor <;> linarith

end Moments

section Gaussian

open Set

private lemma integral_gaussian_poly_le {p A B : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫ t in Ioo (0 : ℝ) 1, (A * t ^ 2 + B * t ^ 3) * Real.exp (-p * t ^ 2) ≤
      A / (2 * p) * (√(Real.pi / p) / 2) + B / (2 * p ^ 2) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ ↦ -(A * s / (2 * p) + B * (s ^ 2 / (2 * p) + 1 / (2 * p ^ 2))) *
        Real.exp (-p * s ^ 2))
      ((A * t ^ 2 + B * t ^ 3) * Real.exp (-p * t ^ 2) -
        A / (2 * p) * Real.exp (-p * t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -p * s ^ 2) (-p * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-p)
    have h2 : HasDerivAt
        (fun s : ℝ ↦ -(A * s / (2 * p) + B * (s ^ 2 / (2 * p) + 1 / (2 * p ^ 2))))
        (-(A / (2 * p) + B * (2 * t / (2 * p)))) t := by
      have h3 : HasDerivAt (fun s : ℝ ↦ A * s / (2 * p)) (A / (2 * p)) t := by
        simpa using ((hasDerivAt_id t).const_mul A).div_const (2 * p)
      have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * p) + 1 / (2 * p ^ 2)) (2 * t / (2 * p)) t := by
        simpa using ((hasDerivAt_pow 2 t).div_const (2 * p)).add_const (1 / (2 * p ^ 2))
      exact (h3.add (h4.const_mul B)).neg
    refine (h2.mul h1.exp).congr_deriv ?_
    field_simp
    ring
  have hc1 : Continuous fun t : ℝ ↦ (A * t ^ 2 + B * t ^ 3) * Real.exp (-p * t ^ 2) := by fun_prop
  have hc2 : Continuous fun t : ℝ ↦ A / (2 * p) * Real.exp (-p * t ^ 2) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc1.sub hc2).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at h
  have h5 : ∫ t in (0 : ℝ)..1, Real.exp (-p * t ^ 2) ≤ √(Real.pi / p) / 2 := by
    rw [← integral_gaussian_Ioi, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set (integrable_exp_neg_mul_sq hp).integrableOn
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le) (Filter.Eventually.of_forall fun t ht ↦ ht.1)
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ A / (2 * p))
  have h7 : 0 ≤ (A * 1 / (2 * p) + B * (1 ^ 2 / (2 * p) + 1 / (2 * p ^ 2))) *
      Real.exp (-p * 1 ^ 2) := by positivity
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h8 : -(A * 0 / (2 * p) + B * (0 ^ 2 / (2 * p) + 1 / (2 * p ^ 2))) *
      Real.exp (-p * 0 ^ 2) = -(B / (2 * p ^ 2)) := by
    simp [div_eq_mul_inv]
  rw [h8] at h
  linarith

end Gaussian

/-- The two bounds for the distance between the characteristic functions of `ν` and of the standard
normal law on which the numerical estimates rest, in terms of the ratio `l`. -/
private def CharFunClose (ν : Measure ℝ) (l : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y →
    ‖charFun ν y - (Real.exp (-(y ^ 2 / 2)) : ℝ)‖ ≤
        l * y * ((y ^ 2 / 6 + l * y ^ 3 / 8) * ((Real.exp (-((1 - l ^ 2) * (y ^ 2 / 2))) +
          Real.exp (-((1 - l ^ 2) * max 0 (y ^ 2 / 2 - l * y ^ 3 / 5)))) / 2)) ∧
      ‖charFun ν y - (Real.exp (-(y ^ 2 / 2)) : ℝ)‖ ≤
        Real.exp (-max 0 (y ^ 2 / 2 - l * y ^ 3 / 5)) + Real.exp (-(y ^ 2 / 2))

section SmallRatio

open Set

private lemma small_ratio_pointwise {l t d : ℝ} (h0 : 0 < l) (h1 : l ≤ 3 / 20)
    (ht : t ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : y = 9 / (4 * l) * t)
    (hd1 : d ≤ l * y * ((y ^ 2 / 6 + l * y ^ 3 / 8) *
      ((Real.exp (-((1 - l ^ 2) * (y ^ 2 / 2))) +
        Real.exp (-((1 - l ^ 2) * max 0 (y ^ 2 / 2 - l * y ^ 3 / 5)))) / 2)))
    (hd2 : d ≤ Real.exp (-max 0 (y ^ 2 / 2 - l * y ^ 3 / 5)) + Real.exp (-(y ^ 2 / 2))) :
    d ≤ t * ((3 / 8 * (9 / (4 * l)) ^ 2 * t ^ 2 + 81 / 128 * (9 / (4 * l)) ^ 2 * t ^ 3) *
      Real.exp (-(57 / 100 * (9 / (4 * l))) ^ 2 * t ^ 2) +
        45 / 8 * Real.exp (-(136 / 625 / l ^ 2))) := by
  have ht0 := ht.1
  have hy0 : 0 < y := by rw [hy]; positivity
  have hly : l * y = 9 / 4 * t := by rw [hy]; field_simp
  have hl2 : l ^ 2 ≤ 9 / 400 := by nlinarith
  have hy2 : 0 < y ^ 2 := by positivity
  rcases le_total t (16 / 45) with h | h
  · have e0 : -(57 / 100 * (9 / (4 * l))) ^ 2 * t ^ 2 = -(3249 / 10000 * y ^ 2) := by
      rw [hy]
      ring
    have h3 : 3249 / 10000 * y ^ 2 ≤ (1 - l ^ 2) * (y ^ 2 / 2) := by nlinarith
    have h4 : 3249 / 10000 * y ^ 2 ≤
        (1 - l ^ 2) * max 0 (y ^ 2 / 2 - l * y ^ 3 / 5) := by
      have h5 : 34 / 100 * y ^ 2 ≤ y ^ 2 / 2 - l * y ^ 3 / 5 := by
        have : l * y ^ 3 = l * y * y ^ 2 := by ring
        rw [this, hly]
        nlinarith
      calc 3249 / 10000 * y ^ 2 ≤ (1 - l ^ 2) * (34 / 100 * y ^ 2) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans (le_max_right _ _)) (by linarith)
    have h6 := Real.exp_le_exp.2 (neg_le_neg h3)
    have h7 := Real.exp_le_exp.2 (neg_le_neg h4)
    have h8 : l * y * (y ^ 2 / 6 + l * y ^ 3 / 8) =
        t * (3 / 8 * (9 / (4 * l)) ^ 2 * t ^ 2 + 81 / 128 * (9 / (4 * l)) ^ 2 * t ^ 3) := by
      have : l * y ^ 3 = l * y * y ^ 2 := by ring
      rw [this, hly, hy]
      ring
    have h9 : 0 < Real.exp (-(136 / 625 / l ^ 2)) := Real.exp_pos _
    rw [e0]
    calc d ≤ _ := hd1
      _ ≤ l * y * ((y ^ 2 / 6 + l * y ^ 3 / 8) * Real.exp (-(3249 / 10000 * y ^ 2))) := by
        gcongr
        linarith
      _ = t * ((3 / 8 * (9 / (4 * l)) ^ 2 * t ^ 2 + 81 / 128 * (9 / (4 * l)) ^ 2 * t ^ 3) *
          Real.exp (-(3249 / 10000 * y ^ 2))) := by
        rw [← mul_assoc, h8, mul_assoc]
      _ ≤ _ := by
        gcongr
        linarith
  · have hw0 : 4 / 5 ≤ l * y := by linarith
    have hw1 : l * y ≤ 9 / 4 := by linarith [ht.2]
    have h3 : 136 / 625 / l ^ 2 ≤ y ^ 2 / 2 - l * y ^ 3 / 5 := by
      rw [div_le_iff₀ (by positivity)]
      have : (y ^ 2 / 2 - l * y ^ 3 / 5) * l ^ 2 = (l * y) ^ 2 / 2 - (l * y) ^ 3 / 5 := by ring
      rw [this]
      generalize l * y = w at hw0 hw1
      nlinarith [mul_nonneg (sub_nonneg.2 hw0) (sub_nonneg.2 hw1),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hw0) (sub_nonneg.2 hw1)) (by linarith : 0 ≤ w)]
    have h4 : 136 / 625 / l ^ 2 ≤ y ^ 2 / 2 := by
      have : 0 ≤ l * y ^ 3 / 5 := by positivity
      linarith
    have h5 := Real.exp_le_exp.2 (neg_le_neg (h3.trans (le_max_right 0 _)))
    have h6 := Real.exp_le_exp.2 (neg_le_neg h4)
    have h9 : 0 < Real.exp (-(136 / 625 / l ^ 2)) := Real.exp_pos _
    have h10 : 0 ≤ (3 / 8 * (9 / (4 * l)) ^ 2 * t ^ 2 + 81 / 128 * (9 / (4 * l)) ^ 2 * t ^ 3) *
        Real.exp (-(57 / 100 * (9 / (4 * l))) ^ 2 * t ^ 2) := by positivity
    calc d ≤ 2 * Real.exp (-(136 / 625 / l ^ 2)) := by linarith
      _ ≤ t * (45 / 8 * Real.exp (-(136 / 625 / l ^ 2))) := by nlinarith
      _ ≤ _ := by
        gcongr
        linarith

private lemma one_sub_mul_bR_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (1 - t) * bR t ≤ 27 / 25 := by
  have h0 := ht.1.le
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  unfold bR
  nlinarith [mul_nonneg h0 (sq_nonneg (t - 1 / 4)), mul_nonneg h0 (sq_nonneg (t - 1 / 5)),
    sq_nonneg (t - 1 / 4), sq_nonneg (t - 1 / 5), mul_nonneg (pow_nonneg h0 3) h1,
    mul_nonneg (pow_nonneg h0 2) h1, mul_nonneg (pow_nonneg h0 3) (sq_nonneg (1 - t)),
    mul_nonneg h0 h1, sq_nonneg (t * (t - 1 / 5)), sq_nonneg (t * (1 - t))]

private lemma abs_sub_le_of_small_ratio {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun s ↦ s) ν) {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 3 / 20)
    (hD : CharFunClose ν l) (x : ℝ) :
    |ν.real (Iic x) - (gaussianReal 0 1).real (Iic x)| ≤ 7655 / 10000 * l := by
  have hπ := Real.pi_pos
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  set T := 9 / (4 * l) with hT
  have hT0 : 0 < T := by positivity
  set p := (57 / 100 * T) ^ 2 with hp
  have hp0 : 0 < p := by positivity
  set C := 45 / 8 * Real.exp (-(136 / 625 / l ^ 2)) with hC
  have hC0 : 0 < C := by positivity
  have hcont : Continuous fun t : ℝ ↦
      (3 / 8 * T ^ 2 * t ^ 2 + 81 / 128 * T ^ 2 * t ^ 3) * Real.exp (-p * t ^ 2) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ ↦
      (3 / 8 * T ^ 2 * t ^ 2 + 81 / 128 * T ^ 2 * t ^ 3) * Real.exp (-p * t ^ 2)) (Ioo 0 1) :=
    (hcont.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have hc : IntegrableOn (fun _ : ℝ ↦ C) (Ioo 0 1) := integrableOn_const (by simp)
  have hic : IntegrableOn (fun t : ℝ ↦ (3 / 8 * T ^ 2 * t ^ 2 + 81 / 128 * T ^ 2 * t ^ 3) *
      Real.exp (-p * t ^ 2) + C) (Ioo 0 1) := hi.add hc
  refine (abs_measureReal_Iic_sub_le hν hT0 x (G := fun t ↦ 27 / 25 / Real.pi *
    ((3 / 8 * T ^ 2 * t ^ 2 + 81 / 128 * T ^ 2 * t ^ 3) * Real.exp (-p * t ^ 2) + C))
    (Integrable.const_mul hic _) fun t ht ↦ ?_).trans ?_
  · obtain ⟨hd1, hd2⟩ := hD (T * t) (mul_pos hT0 ht.1)
    have h2 := small_ratio_pointwise h0 h1 ht rfl hd1 hd2
    have h3 := one_sub_mul_bR_le ht
    have ht0 := ht.1
    have h4 : 0 ≤ (1 - t) * bR t := by
      have h5 : 0 ≤ bR t := by
        unfold bR
        have h6 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht.2.le (by norm_num)
        have h7 : t ^ 2 ≤ t := by nlinarith [ht.2]
        have h8 : 0 ≤ t ^ 4 := by positivity
        linarith
      exact mul_nonneg (by linarith [ht.2]) h5
    set Q := (3 / 8 * T ^ 2 * t ^ 2 + 81 / 128 * T ^ 2 * t ^ 3) * Real.exp (-p * t ^ 2) + C with hQ
    have hQ0 : 0 ≤ Q := by positivity
    calc _ = (1 - t) * bR t / (Real.pi * t) *
          ‖charFun ν (T * t) - (Real.exp (-((T * t) ^ 2 / 2)) : ℝ)‖ := by ring
      _ ≤ (1 - t) * bR t / (Real.pi * t) * (t * Q) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg h4 (by positivity))
      _ = (1 - t) * bR t / Real.pi * Q := by field_simp
      _ ≤ 27 / 25 / Real.pi * Q := by gcongr
  · have h2 := integral_gaussian_poly_le (p := p) (A := 3 / 8 * T ^ 2) (B := 81 / 128 * T ^ 2) hp0
      (by positivity) (by positivity)
    rw [integral_const_mul, integral_add hi hc]
    have h3 : ∫ _ in Ioo (0 : ℝ) 1, C = C := by simp
    rw [h3]
    have hTl : T * l = 9 / 4 := by rw [hT]; field_simp
    have hTi : 1 / T = 4 / 9 * l := by rw [hT]; field_simp
    have hs1 : √Real.pi ≤ 17725 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have hs2 : √(2 * Real.pi) ≤ 25067 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have hs3 : √(Real.pi / p) = √Real.pi / (57 / 100 * T) := by
      rw [Real.sqrt_div hπ.le, hp, Real.sqrt_sq (by positivity)]
    have I1 : 3 / 8 * T ^ 2 / (2 * p) * (√(Real.pi / p) / 2) ≤ 399 / 1000 * l := by
      have e : 3 / 8 * T ^ 2 / (2 * p) * (√(Real.pi / p) / 2) =
          312500 / 617310 * √Real.pi * (1 / T) := by
        rw [hs3, hp]
        field_simp
        norm_num
      rw [e, hTi]
      nlinarith
    have I2 : 81 / 128 * T ^ 2 / (2 * p ^ 2) ≤ 89 / 1000 * l := by
      have e : 81 / 128 * T ^ 2 / (2 * p ^ 2) =
          81 / 256 / (57 / 100) ^ 4 * (1 / T) ^ 2 := by
        rw [hp]
        field_simp
        norm_num
      rw [e, hTi]
      nlinarith
    have I3 : C ≤ 103 / 1000 * l := by
      have h4 := Real.pow_div_factorial_le_exp (136 / 625 / l ^ 2) (by positivity) 4
      have h5 : Real.exp (-(136 / 625 / l ^ 2)) ≤ 24 / (136 / 625) ^ 4 * l ^ 8 := by
        rw [Real.exp_neg]
        refine (inv_anti₀ (by positivity) h4).trans (le_of_eq ?_)
        simp only [Nat.factorial]
        push_cast
        field_simp
      have h6 : l ^ 7 ≤ (3 / 20) ^ 7 := pow_le_pow_left₀ h0.le h1 7
      rw [hC]
      calc _ ≤ 45 / 8 * (24 / (136 / 625) ^ 4 * l ^ 8) := by gcongr
        _ = 45 / 8 * (24 / (136 / 625) ^ 4) * l ^ 7 * l := by ring
        _ ≤ 45 / 8 * (24 / (136 / 625) ^ 4) * (3 / 20) ^ 7 * l := by gcongr
        _ ≤ _ := by
          gcongr
          norm_num
    have I4 : √(2 * Real.pi) / (2 * T) ≤ 5571 / 10000 * l := by
      have e : √(2 * Real.pi) / (2 * T) = √(2 * Real.pi) / 2 * (1 / T) := by field_simp
      rw [e, hTi]
      nlinarith
    have h7 : 27 / 25 / Real.pi ≤ 3438 / 10000 := by
      rw [div_le_iff₀ hπ]
      linarith
    have h8 : 27 / 25 / Real.pi * ((∫ t in Ioo (0 : ℝ) 1,
        (3 / 8 * T ^ 2 * t ^ 2 + 81 / 128 * T ^ 2 * t ^ 3) * Real.exp (-p * t ^ 2)) + C) ≤
        3438 / 10000 * (591 / 1000 * l) := by
      refine (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right h7 (by positivity))
    linarith

end SmallRatio

section GridRatio

open Set

private lemma abs_sub_le_of_grid_ratio {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun s ↦ s) ν) {l : ℝ} (h0 : 3 / 20 ≤ l) (h1 : l ≤ 71 / 100)
    (hD : CharFunClose ν l) (x : ℝ) :
    |ν.real (Iic x) - (gaussianReal 0 1).real (Iic x)| ≤ 7655 / 10000 * l := by
  obtain ⟨a, b, ha, hb, hal, hlb, hc⟩ := exists_gCheck h0 h1
  have hl : 0 < l := by linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hπ := Real.pi_pos
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hS := gS_pos
  have hR : 0 < 112 / l := by positivity
  have hn : 112 / l ≤ ((112000 / a + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ (div_le_natDiv_add_one 112000 ha)
    rw [div_le_div_iff₀ hl ha']
    push_cast
    linarith
  obtain ⟨i1, i2⟩ := integral_floor_scale_le (k := fun j ↦ (gCell a b j : ℝ) / gS)
    (fun j ↦ by positivity) hR hn
  have hsum : ∑ j ∈ Finset.range (112000 / a + 1), (gCell a b j : ℝ) / gS ≤ 399 / 10 := by
    have h2 : 10 * gSum a b (112000 / a + 1) ≤ 399 * gS := by simpa [gCheck] using hc
    rw [← Finset.sum_div, div_le_iff₀ hS, ← Nat.cast_sum, ← gSum_eq]
    have h3 : (10 : ℝ) * gSum a b (112000 / a + 1) ≤ 399 * gS := by exact_mod_cast h2
    linarith
  have hT : 0 < 14 / (5 * l) := by positivity
  refine (abs_measureReal_Iic_sub_le hν hT x
    (G := fun t ↦ 14 / (5 * Real.pi) * ((gCell a b ⌊112 / l * t⌋₊ : ℝ) / gS))
    (i1.const_mul _) fun t ht ↦ ?_).trans ?_
  · have ht0 := ht.1
    set y := 14 / (5 * l) * t with hy
    have hy0 : 0 < y := by positivity
    have hly : 5 / 14 * (l * y) = t := by rw [hy]; field_simp
    have hly0 : 0 < l * y := by positivity
    have hRy : 112 / l * t = 40 * y := by rw [hy]; field_simp; norm_num
    obtain ⟨hd1, hd2⟩ := hD y hy0
    set d := ‖charFun ν y - (Real.exp (-(y ^ 2 / 2)) : ℝ)‖ with hd
    have hd0 : 0 ≤ d := norm_nonneg _
    have hdg : d / (l * y) * (l * y) = d := div_mul_cancel₀ _ hly0.ne'
    have hf1 := Nat.floor_le (by positivity : 0 ≤ 112 / l * t)
    have hf2 := Nat.lt_floor_add_one (112 / l * t)
    set j := ⌊112 / l * t⌋₊
    rw [hRy] at hf1 hf2
    have hj1 : (j : ℝ) / 40 ≤ y := by linarith
    have hj2 : y ≤ ((j : ℝ) + 1) / 40 := by linarith
    have hg := le_gRem (g := d / (l * y)) ha hb hal hlb hj1 hj2 hy0
      (by rw [div_le_iff₀ hly0]; exact hd1.trans (le_of_eq (by ring))) (by rwa [hdg])
    have h2 := le_gCell ha hal hlb hj1 hj2 hy0 (by rw [hly]; exact ht.2) (by positivity) hg
    rw [hly] at h2
    have h3 : (1 - t) / (Real.pi * t) * bR t * d =
        14 / (5 * Real.pi) * ((1 - t) * bR t * (d / (l * y))) := by
      have h4 : l * y = 14 / 5 * t := by linarith
      rw [h4]
      field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · rw [integral_const_mul]
    have h2 : √(2 * Real.pi) / (2 * (14 / (5 * l))) ≤ 4477 / 10000 * l := by
      have hs2 : √(2 * Real.pi) ≤ 25067 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      have e : √(2 * Real.pi) / (2 * (14 / (5 * l))) = √(2 * Real.pi) * (5 / 28) * l := by
        field_simp
        norm_num
      rw [e]
      nlinarith
    have h3 : 14 / (5 * Real.pi) * ∫ t in Ioo (0 : ℝ) 1, (gCell a b ⌊112 / l * t⌋₊ : ℝ) / gS ≤
        3176 / 10000 * l := by
      have h4 : (∑ j ∈ Finset.range (112000 / a + 1), (gCell a b j : ℝ) / gS) / (112 / l) ≤
          399 / 10 / (112 / l) := by gcongr
      refine (mul_le_mul_of_nonneg_left (i2.trans h4) (by positivity)).trans ?_
      have e : 14 / (5 * Real.pi) * (399 / 10 / (112 / l)) = 399 / 400 / Real.pi * l := by
        field_simp
        norm_num
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hl.le
      rw [div_le_iff₀ hπ]
      linarith
    linarith

end GridRatio

/-- **Statement of Shiganov's Berry–Esseen bound.** The proposition that the Berry–Esseen
constant $C_0$ is at most $0.7655$. Here $C_0$ is the infimum of the real numbers $C$ such that
for every probability measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third
absolute moment $\beta_3 = \int |x|^3 \, d\mu(x)$, and every integer $n \ge 1$, the distribution
function $F_n$ of $(X_1 + \dots + X_n)/\sqrt{n}$, where $X_1, \dots, X_n$ are independent with
law $\mu$, satisfies $\sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)| \le C \beta_3 / \sqrt{n}$; here
$\Phi$ is the standard normal distribution function.

Source: catalogue C19a, upper row Shi1986; retained Shevtsova2011 introduction reports it. -/
def shiganov1986UpperBound : Prop := value ≤ (7655 / 10000 : ℝ)

/-- **Shiganov's upper bound for the Berry–Esseen constant.** The Berry–Esseen constant $C_0$ is
at most $0.7655$. Here $C_0$ is the infimum of the real numbers $C$ such that for every
probability measure $\mu$ on $\mathbb{R}$ with mean $0$, variance $1$ and finite third absolute
moment $\beta_3 = \int |x|^3 \, d\mu(x)$, and every integer $n \ge 1$, the distribution function
$F_n$ of $(X_1 + \dots + X_n)/\sqrt{n}$, where $X_1, \dots, X_n$ are independent with law $\mu$,
satisfies $\sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)| \le C \beta_3 / \sqrt{n}$; here $\Phi$ is
the standard normal distribution function.

Source: catalogue C19a, Shi1986 upper row. -/
public theorem shiganov1986UpperBound_holds : shiganov1986UpperBound := by
  refine value_le_of_isAdmissible fun μ hμ n ↦ ?_
  have := normalizedLaw_probability hμ n
  have hr : 0 < √(n.1 : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast n.2)
  have hl : 0 < thirdMoment μ / √(n.1 : ℝ) := div_pos (thirdMoment_positive hμ) hr
  have hD : CharFunClose (normalizedLaw μ n) (thirdMoment μ / √(n.1 : ℝ)) :=
    fun _ hy ↦ norm_charFun_normalizedLaw_sub_le hμ n rfl hy
  obtain ⟨i1, i2, m1, m2⟩ := moments_normalizedLaw hμ n
  rw [error_le_iff, mul_div_assoc]
  intro x
  rw [normalCDF, cdf_eq_real, cdf_eq_real]
  rcases le_total (thirdMoment μ / √(n.1 : ℝ)) (3 / 20) with h | h
  · exact abs_sub_le_of_small_ratio i1 hl h hD x
  rcases le_total (thirdMoment μ / √(n.1 : ℝ)) (71 / 100) with h' | h'
  · exact abs_sub_le_of_grid_ratio i1 h h' hD x
  · exact (abs_real_Iic_sub_le i1 i2 m1 m2 x).trans (by linarith)

end BerryEsseenWanted
