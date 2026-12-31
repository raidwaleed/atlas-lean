/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.Blocks
import MathlibExt.NumberTheory.ZetaTwelfthMoment.Polynomial
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The tail from the twelfth moment on the critical line

For positive integers `n` and `i ∈ ℕ`, the weight `(cutoff (n / 2^(i+1)) - cutoff (n / 2^i))
n^(-3/14)` equals `2^(-3i/14) ψ(log n - i log 2)` for the fixed smooth compactly supported profile
`ψ(v) = e^(-3v/14) (cutoff (e^v / 2) - cutoff e^v)`. Fourier inversion of `ψ` writes the `i`-th
dyadic piece of the tail at real part `5/7` as `2^(-3i/14)` times the integral over `ξ` of
`ψ̂(ξ) exp(-2π I ξ i log 2) polynomial T (t + 2πξ)` (`I` the imaginary unit), so its modulus is
at most `2^(-3i/14)` times the integral of `|polynomial T (t + 2πξ)|` against `|ψ̂(ξ)| dξ`.
Summing the pieces from `2^K` on and applying Hölder's inequality and Fubini's theorem transfers
`polynomial_twelfth_moment_le_log`; the rapid decay of `ψ̂` controls large translations.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex MeasureTheory
open MetaMathlibExt.ZetaTwelfthMoment (cutoff polynomial polynomial_eq coeff term)
open scoped Real FourierTransform SchwartzMap ContDiff

/- The profile of the dyadic pieces. -/
private def prof (v : ℝ) : ℝ :=
  Real.exp (-(3 / 14) * v) * (cutoff (Real.exp v / 2) - cutoff (Real.exp v))

private lemma prof_contDiff : ContDiff ℝ ∞ prof := by
  have hc : ContDiff ℝ ∞ ⇑cutoff := cutoff.contDiff
  unfold prof
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
    ((hc.comp (Real.contDiff_exp.div_const 2)).sub (hc.comp Real.contDiff_exp))

private lemma prof_eq_zero {v : ℝ} (h : v ≤ 0 ∨ Real.log 4 ≤ v) : prof v = 0 := by
  have he : 0 < Real.exp v := Real.exp_pos v
  rcases h with h | h
  · have h1 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr h
    rw [prof, ZetaTwelfthMoment.cutoff_one, ZetaTwelfthMoment.cutoff_one, sub_self, mul_zero]
    · rw [abs_of_pos he]; exact h1
    · rw [abs_of_pos (by positivity)]; linarith
  · have h4 : 4 ≤ Real.exp v := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]; exact Real.exp_le_exp.mpr h
    rw [prof, ZetaTwelfthMoment.cutoff_zero, ZetaTwelfthMoment.cutoff_zero, sub_self, mul_zero]
    · rw [abs_of_pos he]; linarith
    · rw [abs_of_pos (by positivity)]; linarith

private lemma prof_hasCompactSupport : HasCompactSupport (fun v : ℝ => (prof v : ℂ)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := Real.log 4)) fun v hv => ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
  rw [prof_eq_zero (hv.imp le_of_lt le_of_lt), Complex.ofReal_zero]

/- The profile as a Schwartz function. -/
private def profS : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap prof_hasCompactSupport
    (Complex.ofRealCLM.contDiff.comp prof_contDiff)

private lemma profS_apply (v : ℝ) : profS v = (prof v : ℂ) := rfl

/- Fourier inversion for the profile. -/
private lemma prof_inversion (v : ℝ) :
    (prof v : ℂ) = ∫ ξ : ℝ, cexp (↑(2 * π * (ξ * v)) * I) * 𝓕 profS ξ := by
  have h := congrFun (profS.continuous.fourierInv_fourier_eq profS.integrable
    (𝓕 profS).integrable) v
  rw [← profS_apply, ← h, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul, Real.inner_apply, SchwartzMap.fourier_coe]

/- The weight of a dyadic piece in terms of the profile. -/
private lemma weight_eq_prof {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (cutoff (n / 2 ^ (i + 1)) - cutoff (n / 2 ^ i)) * (n : ℝ) ^ (-(3 / 14 : ℝ)) =
      (2 : ℝ) ^ (-(3 / 14 : ℝ) * i) * prof (Real.log n - i * Real.log 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he : Real.exp (Real.log n - i * Real.log 2) = n / 2 ^ i := by
    rw [Real.exp_sub, Real.exp_log hn0, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [prof, he, div_div, ← pow_succ]
  have h1 : Real.exp (-(3 / 14) * (Real.log n - i * Real.log 2)) =
      (n : ℝ) ^ (-(3 / 14 : ℝ)) * (2 : ℝ) ^ ((3 / 14 : ℝ) * i) := by
    rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    congr 1; ring
  rw [h1]
  have h2 : (2 : ℝ) ^ (-(3 / 14 : ℝ) * i) * (2 : ℝ) ^ ((3 / 14 : ℝ) * i) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  calc (cutoff (n / 2 ^ (i + 1)) - cutoff (n / 2 ^ i)) * (n : ℝ) ^ (-(3 / 14 : ℝ))
      = ((2 : ℝ) ^ (-(3 / 14 : ℝ) * i) * (2 : ℝ) ^ ((3 / 14 : ℝ) * i)) *
        ((cutoff (n / 2 ^ (i + 1)) - cutoff (n / 2 ^ i)) * (n : ℝ) ^ (-(3 / 14 : ℝ))) := by
        rw [h2, one_mul]
    _ = _ := by ring

/- A dyadic piece of the tail, with the coefficients of the critical-line polynomial. -/
private def piece (T : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊64 * T⌋₊, coeff T n *
    ↑((cutoff (n / 2 ^ (i + 1)) - cutoff (n / 2 ^ i)) * (n : ℝ) ^ (-(3 / 14 : ℝ))) *
      cexp (↑(t * Real.log n) * I)

/- The integral of `|polynomial T (t + 2πξ)|` against `|ψ̂(ξ)| dξ`. -/
private def avg (T t : ℝ) : ℝ := ∫ ξ : ℝ, ‖𝓕 profS ξ‖ * ‖polynomial T (t + 2 * π * ξ)‖

private lemma integrable_fourier_mul_bdd {g : ℝ → ℂ} (hg : Continuous g) {B : ℝ}
    (hB : ∀ ξ, ‖g ξ‖ ≤ B) : Integrable (fun ξ : ℝ => g ξ * 𝓕 profS ξ) := by
  have hi : Integrable (fun ξ : ℝ => 𝓕 profS ξ) := (𝓕 profS).integrable
  exact hi.bdd_mul hg.aestronglyMeasurable (Filter.Eventually.of_forall hB)

private lemma norm_piece_le (T : ℝ) (i : ℕ) (t : ℝ) :
    ‖piece T i t‖ ≤ (2 : ℝ) ^ (-(3 / 14 : ℝ) * i) * avg T t := by
  set c : ℝ := (2 : ℝ) ^ (-(3 / 14 : ℝ) * i) with hc
  have hc0 : 0 ≤ c := by positivity
  -- each summand as an integral
  set f : ℕ → ℝ → ℂ := fun n ξ => coeff T n * (c : ℂ) * cexp (↑(t * Real.log n) * I) *
    (cexp (↑(2 * π * (ξ * (Real.log n - i * Real.log 2))) * I) * 𝓕 profS ξ) with hf
  have hsum : piece T i t = ∑ n ∈ Icc 1 ⌊64 * T⌋₊, ∫ ξ : ℝ, f n ξ := by
    rw [piece]
    refine sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    rw [weight_eq_prof hn1 i, hf]
    simp only
    rw [integral_const_mul, ← prof_inversion]
    push_cast; ring
  have hint : ∀ n ∈ Icc 1 ⌊64 * T⌋₊, Integrable (f n) := by
    intro n _
    have h1 : Integrable (fun ξ : ℝ =>
        cexp (↑(2 * π * (ξ * (Real.log n - i * Real.log 2))) * I) * 𝓕 profS ξ) := by
      refine integrable_fourier_mul_bdd (by fun_prop) (B := 1) fun ξ => ?_
      rw [Complex.norm_exp_ofReal_mul_I]
    exact h1.const_mul _
  rw [hsum, ← integral_finsetSum _ hint]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [avg, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hpt : ∑ n ∈ Icc 1 ⌊64 * T⌋₊, f n ξ = ((c : ℂ) * 𝓕 profS ξ *
      cexp (↑(-(2 * π * ξ * (i * Real.log 2))) * I)) * polynomial T (t + 2 * π * ξ) := by
    rw [polynomial_eq, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [hf, term]
    simp only
    have e : cexp (↑(t * Real.log n) * I) * cexp (↑(2 * π * (ξ * (Real.log n - i * Real.log 2))) *
        I) =
        cexp (↑(-(2 * π * ξ * (i * Real.log 2))) * I) * cexp (↑((t + 2 * π * ξ) * Real.log n) *
            I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc coeff T n * (c : ℂ) * cexp (↑(t * Real.log n) * I) *
          (cexp (↑(2 * π * (ξ * (Real.log n - i * Real.log 2))) * I) * 𝓕 profS ξ)
        = coeff T n * (c : ℂ) * 𝓕 profS ξ * (cexp (↑(t * Real.log n) * I) *
          cexp (↑(2 * π * (ξ * (Real.log n - i * Real.log 2))) * I)) := by ring
      _ = _ := by rw [e]; ring
  simp only
  rw [hpt, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  ring

private lemma telescope (n : ℕ) (K j : ℕ) :
    ∑ i ∈ Ico K (K + j), (cutoff (n / 2 ^ (i + 1)) - cutoff (n / 2 ^ i)) =
      cutoff (n / 2 ^ (K + j)) - cutoff (n / 2 ^ K) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), ih]
    ring

/- For `T ≥ 1` and `64 T ≤ 2^(K+j)`, the tail beyond `2^K` as the sum of the dyadic pieces with
`K ≤ i < K + j`. -/
private lemma tail_eq_sum {T : ℝ} (hT : 1 ≤ T) (K j : ℕ) (hj : 64 * T ≤ 2 ^ (K + j)) (t : ℝ) :
    tail (5 / 7) T (2 ^ K) t = ∑ i ∈ Ico K (K + j), piece T i t := by
  rw [tail]
  simp only [piece]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
  have hnL : (n : ℝ) ≤ 64 * T := by
    have := (mem_Icc.mp hn).2
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hc1 : cutoff (n / 2 ^ (K + j)) = 1 := by
    apply ZetaTwelfthMoment.cutoff_one
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  rw [← sum_mul]
  have hw : ∑ i ∈ Ico K (K + j),
      (((cutoff (n / 2 ^ (i + 1)) - cutoff (n / 2 ^ i)) * (n : ℝ) ^ (-(3 / 14 : ℝ)) : ℝ) : ℂ) =
      (((1 - cutoff (n / 2 ^ K)) * (n : ℝ) ^ (-(3 / 14 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, ← sum_mul, telescope, hc1]
  rw [← mul_sum, hw, coeff]
  have hpow : 1 / Real.sqrt n * (n : ℝ) ^ (-(3 / 14 : ℝ)) = (n : ℝ) ^ (-(5 / 7 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
    norm_num
  have : (cutoff (n / (32 * T)) * (1 - cutoff (n / 2 ^ K)) * (n : ℝ) ^ (-(5 / 7 : ℝ)) : ℝ) =
      cutoff (n / (32 * T)) / Real.sqrt n * ((1 - cutoff (n / 2 ^ K)) *
        (n : ℝ) ^ (-(3 / 14 : ℝ))) := by
    rw [← hpow]; ring
  rw [this]
  push_cast
  ring

/- For `T ≥ 1`, the modulus of the tail beyond `2^K` is at most `2^(-3K/14) / (1 - 2^(-3/14))`
times the weighted integral of the polynomial's modulus. -/
private lemma norm_tail_le {T : ℝ} (hT : 1 ≤ T) (K : ℕ) (t : ℝ) :
    ‖tail (5 / 7) T (2 ^ K) t‖ ≤
      (1 - (2 : ℝ) ^ (-(3 / 14 : ℝ)))⁻¹ * ((2 : ℝ) ^ K) ^ (-(3 / 14 : ℝ)) * avg T t := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (64 * T / 2 ^ K) (by norm_num : (1 : ℝ) < 2)
  have hj' : 64 * T ≤ 2 ^ (K + j) := by
    rw [pow_add]; rw [div_lt_iff₀ (by positivity)] at hj; linarith
  set r : ℝ := (2 : ℝ) ^ (-(3 / 14 : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have havg : 0 ≤ avg T t := integral_nonneg fun ξ => by positivity
  have hri : ∀ i : ℕ, (2 : ℝ) ^ (-(3 / 14 : ℝ) * i) = r ^ i := fun i => by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hrK : ((2 : ℝ) ^ K) ^ (-(3 / 14 : ℝ)) = r ^ K := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  rw [tail_eq_sum hT K j hj' t, hrK]
  calc ‖∑ i ∈ Ico K (K + j), piece T i t‖ ≤ ∑ i ∈ Ico K (K + j), ‖piece T i t‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Ico K (K + j), r ^ i * avg T t := by
        refine sum_le_sum fun i _ => ?_
        rw [← hri]; exact norm_piece_le T i t
    _ = (∑ i ∈ Ico K (K + j), r ^ i) * avg T t := by rw [sum_mul]
    _ ≤ (r ^ K / (1 - r)) * avg T t :=
        mul_le_mul_of_nonneg_right (geom_sum_Ico_le_of_lt_one hr0 hr1) havg
    _ = (1 - r)⁻¹ * r ^ K * avg T t := by rw [div_eq_inv_mul]

private lemma norm_polynomial_le {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : ‖polynomial T s‖ ≤ 64 * T := by
  rw [polynomial_eq]
  calc ‖∑ n ∈ Icc 1 ⌊64 * T⌋₊, term T s n‖ ≤ ∑ n ∈ Icc 1 ⌊64 * T⌋₊, ‖term T s n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 ⌊64 * T⌋₊, (1 : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        rw [term, coeff, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
        rw [abs_div, abs_of_nonneg cutoff.nonneg, abs_of_pos (by linarith)]
        rw [div_le_one (by linarith)]
        exact cutoff.le_one.trans h1
    _ = (⌊64 * T⌋₊ : ℝ) := by simp
    _ ≤ 64 * T := Nat.floor_le (by positivity)

private lemma tangent12 {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    12 * c ^ 11 * x ≤ 11 * c ^ 12 + x ^ 12 := by
  have h0 : 0 ≤ x / c := by positivity
  have h := one_add_mul_le_pow (a := x / c - 1) (by linarith) 12
  rw [show 1 + (x / c - 1) = x / c by ring, div_pow, le_div_iff₀ (by positivity)] at h
  have e : (1 + ((12 : ℕ) : ℝ) * (x / c - 1)) * c ^ 12 = 12 * c ^ 11 * x - 11 * c ^ 12 := by
    field_simp; push_cast; ring
  linarith

/- Hölder's inequality for the averaged polynomial. -/
private lemma avg_pow_le {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    avg T t ^ 12 ≤ (∫ ξ : ℝ, ‖𝓕 profS ξ‖) ^ 11 *
      ∫ ξ : ℝ, ‖𝓕 profS ξ‖ * ‖polynomial T (t + 2 * π * ξ)‖ ^ 12 := by
  set w : ℝ → ℝ := fun ξ => ‖𝓕 profS ξ‖ with hw
  set h : ℝ → ℝ := fun ξ => ‖polynomial T (t + 2 * π * ξ)‖ with hh
  have hwi : Integrable w := (𝓕 profS).integrable.norm
  have hhc : Continuous h := by
    have := ZetaTwelfthMoment.continuous_polynomial T
    exact (this.comp (continuous_const.add (continuous_const.mul continuous_id))).norm
  have hhB : ∀ ξ, ‖h ξ‖ ≤ 64 * T := fun ξ => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_polynomial_le hT _
  have hh12B : ∀ ξ, ‖h ξ ^ 12‖ ≤ (64 * T) ^ 12 := fun ξ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hhB ξ) 12
  have hwh : Integrable (fun ξ => h ξ * w ξ) :=
    hwi.bdd_mul hhc.aestronglyMeasurable (Filter.Eventually.of_forall hhB)
  have hwh12 : Integrable (fun ξ => h ξ ^ 12 * w ξ) :=
    hwi.bdd_mul (hhc.pow 12).aestronglyMeasurable (Filter.Eventually.of_forall hh12B)
  set A := ∫ ξ, w ξ with hA
  set G := avg T t with hG
  set H := ∫ ξ, w ξ * h ξ ^ 12 with hH
  have hGe : G = ∫ ξ, h ξ * w ξ := by
    rw [hG, avg]; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hw, hh]; ring
  have hHe : H = ∫ ξ, h ξ ^ 12 * w ξ := by
    rw [hH]; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only; ring
  have hA0 : 0 ≤ A := integral_nonneg fun ξ => norm_nonneg _
  have hG0 : 0 ≤ G := by rw [hGe]; exact integral_nonneg fun ξ => by positivity
  have hH0 : 0 ≤ H := by rw [hH]; exact integral_nonneg fun ξ => by positivity
  have hGA : G ≤ 64 * T * A := by
    rw [hGe, hA, ← integral_const_mul]
    refine integral_mono hwh (hwi.const_mul _) fun ξ => ?_
    have := hhB ξ
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  rcases hA0.eq_or_lt with hA' | hA'
  · have : G ≤ 0 := by rw [← hA', mul_zero] at hGA; exact hGA
    have hG' : G = 0 := le_antisymm this hG0
    rw [hG']; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases hG0.eq_or_lt with hG' | hG'
  · rw [← hG']; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  set c := G / A with hc
  have hcpos : 0 < c := div_pos hG' hA'
  have hint : 12 * c ^ 11 * G ≤ 11 * c ^ 12 * A + H := by
    rw [hGe, hA, hHe, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine integral_mono (hwh.const_mul _) ((hwi.const_mul _).add hwh12) fun ξ => ?_
      have ht := tangent12 (norm_nonneg (polynomial T (t + 2 * π * ξ))) hcpos
      have hw0 : 0 ≤ w ξ := norm_nonneg _
      simp only [hh] at ht ⊢
      nlinarith
    · exact hwi.const_mul _
    · exact hwh12
  have e1 : 12 * c ^ 11 * G * A ^ 11 = 12 * G ^ 12 := by
    rw [hc]; field_simp
  have e2 : 11 * c ^ 12 * A * A ^ 11 = 11 * G ^ 12 := by
    rw [hc]; field_simp
  have hA11 : 0 ≤ A ^ 11 := by positivity
  have := mul_le_mul_of_nonneg_right hint hA11
  rw [e1, add_mul, e2] at this
  linarith

/- Fubini: the weighted twelfth moment of the translated polynomials over `[T, 2T]`. -/
private lemma integral_weighted_le :
    ∃ C T₀ : ℝ, ∀ {T : ℝ}, T₀ ≤ T →
      IntegrableOn (fun t => ∫ ξ : ℝ, ‖𝓕 profS ξ‖ * ‖polynomial T (t + 2 * π * ξ)‖ ^ 12)
        (Set.Ioc T (2 * T)) ∧
      ∫ t in T..2 * T, ∫ ξ : ℝ, ‖𝓕 profS ξ‖ * ‖polynomial T (t + 2 * π * ξ)‖ ^ 12 ≤
        C * T ^ 2 * Real.log T ^ 16 := by
  obtain ⟨C₀, T₀', hP⟩ := ZetaTwelfthMoment.polynomial_twelfth_moment_le_log
  set w : ℝ → ℝ := fun ξ => ‖𝓕 profS ξ‖ with hw
  have hwi : Integrable w := (𝓕 profS).integrable.norm
  have hw11 : Integrable (fun ξ : ℝ => |ξ| ^ 11 * w ξ) := by
    have := (𝓕 profS).integrable_pow_mul volume 11
    simpa [Real.norm_eq_abs] using this
  set A := ∫ ξ, w ξ with hA
  set I₁₁ := ∫ ξ, |ξ| ^ 11 * w ξ with hI
  refine ⟨max C₀ 0 * A + 64 ^ 12 * (4 * π) ^ 11 * I₁₁, max T₀' 3, fun {T} hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := by linarith
  have hT₀ : T₀' ≤ T := le_trans (le_max_left _ _) hT
  have hPc : Continuous (polynomial T) := ZetaTwelfthMoment.continuous_polynomial T
  set F : ℝ × ℝ → ℝ := fun z => w z.2 * ‖polynomial T (z.1 + 2 * π * z.2)‖ ^ 12 with hF
  have hFc : Continuous F := by
    have hwc : Continuous w := (𝓕 profS).continuous.norm
    exact (hwc.comp continuous_snd).mul
      ((hPc.comp (continuous_fst.add (continuous_const.mul continuous_snd))).norm.pow 12)
  have hFint : Integrable F ((volume.restrict (Set.Ioc T (2 * T))).prod volume) := by
    refine Integrable.mono' ((integrable_const ((64 * T) ^ 12)).mul_prod hwi)
      hFc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have h1 : ‖polynomial T (z.1 + 2 * π * z.2)‖ ^ 12 ≤ (64 * T) ^ 12 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_polynomial_le hTpos.le _) 12
    rw [hF, Real.norm_of_nonneg (by positivity)]
    calc w z.2 * ‖polynomial T (z.1 + 2 * π * z.2)‖ ^ 12 ≤ w z.2 * (64 * T) ^ 12 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (64 * T) ^ 12 * w z.2 := mul_comm _ _
  refine ⟨hFint.integral_prod_left, ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hswap := integral_integral_swap (f := fun t ξ => F (t, ξ)) hFint
  rw [show (fun t => ∫ ξ : ℝ, ‖𝓕 profS ξ‖ * ‖polynomial T (t + 2 * π * ξ)‖ ^ 12) =
    fun t => ∫ ξ, F (t, ξ) from rfl, hswap]
  set a : ℝ := max C₀ 0 * T ^ 2 * Real.log T ^ 16 with ha
  set b : ℝ := 64 ^ 12 * (4 * π) ^ 11 * T ^ 2 with hb
  have hinner : ∀ ξ : ℝ, ∫ t in Set.Ioc T (2 * T), F (t, ξ) ≤ w ξ * (a + b * |ξ| ^ 11) := by
    intro ξ
    have e1 : ∫ t in Set.Ioc T (2 * T), F (t, ξ) =
        w ξ * ∫ s in (T + 2 * π * ξ)..(2 * T + 2 * π * ξ), ‖polynomial T s‖ ^ 12 := by
      rw [hF]; simp only
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_add_right (fun s => ‖polynomial T s‖ ^ 12)]
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hint : ∀ x y : ℝ, IntervalIntegrable (fun s => ‖polynomial T s‖ ^ 12) volume x y :=
      fun x y => (hPc.norm.pow 12).intervalIntegrable x y
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b * |ξ| ^ 11 := by positivity
    by_cases hξ : |2 * π * ξ| ≤ T / 2
    · have h1 : T / 2 ≤ T + 2 * π * ξ := by linarith [neg_abs_le (2 * π * ξ)]
      have h2 : 2 * T + 2 * π * ξ ≤ 3 * T := by linarith [le_abs_self (2 * π * ξ)]
      have hmono := intervalIntegral.integral_mono_interval h1 (by linarith) h2
        (Filter.Eventually.of_forall fun s => by positivity) (hint (T / 2) (3 * T))
      have hP' := hP T hT₀
      have hC : C₀ * T ^ 2 * Real.log T ^ 16 ≤ a := by
        rw [ha]; gcongr; exact le_max_left _ _
      linarith
    · push Not at hξ
      have hbound : ∫ s in (T + 2 * π * ξ)..(2 * T + 2 * π * ξ), ‖polynomial T s‖ ^ 12 ≤
          T * (64 * T) ^ 12 := by
        have h := intervalIntegral.integral_mono_on (a := T + 2 * π * ξ) (b := 2 * T + 2 * π * ξ)
          (by linarith) (hint _ _)
          (intervalIntegrable_const (c := (64 * T) ^ 12))
          (fun s _ => pow_le_pow_left₀ (norm_nonneg _) (norm_polynomial_le hTpos.le s) 12)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h
        have e : 2 * T + 2 * π * ξ - (T + 2 * π * ξ) = T := by ring
        rw [e] at h
        exact h
      have hξ' : T < 4 * π * |ξ| := by
        have : |2 * π * ξ| = 2 * π * |ξ| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        rw [this] at hξ; linarith
      have hpow : T ^ 11 ≤ (4 * π * |ξ|) ^ 11 := pow_le_pow_left₀ hTpos.le hξ'.le 11
      have : T * (64 * T) ^ 12 ≤ b * |ξ| ^ 11 := by
        rw [hb]
        have e : 64 ^ 12 * (4 * π) ^ 11 * T ^ 2 * |ξ| ^ 11 = 64 ^ 12 * T ^ 2 * (4 * π *
            |ξ|) ^ 11 := by
          ring
        rw [e]
        calc T * (64 * T) ^ 12 = 64 ^ 12 * T ^ 2 * T ^ 11 := by ring
          _ ≤ 64 ^ 12 * T ^ 2 * (4 * π * |ξ|) ^ 11 := by gcongr
      linarith
  have hbd : Integrable (fun ξ : ℝ => w ξ * (a + b * |ξ| ^ 11)) := by
    have : (fun ξ : ℝ => w ξ * (a + b * |ξ| ^ 11)) =
        fun ξ => a * w ξ + b * (|ξ| ^ 11 * w ξ) := by funext ξ; ring
    rw [this]; exact (hwi.const_mul a).add (hw11.const_mul b)
  calc ∫ ξ, ∫ t in Set.Ioc T (2 * T), F (t, ξ)
      ≤ ∫ ξ, w ξ * (a + b * |ξ| ^ 11) := integral_mono hFint.integral_prod_right hbd hinner
    _ = a * A + b * I₁₁ := by
        have : (fun ξ : ℝ => w ξ * (a + b * |ξ| ^ 11)) =
            fun ξ => a * w ξ + b * (|ξ| ^ 11 * w ξ) := by funext ξ; ring
        rw [this, integral_add (hwi.const_mul a) (hw11.const_mul b), integral_const_mul,
          integral_const_mul]
    _ ≤ (max C₀ 0 * A + 64 ^ 12 * (4 * π) ^ 11 * I₁₁) * T ^ 2 * Real.log T ^ 16 := by
        have hlog : 1 ≤ Real.log T := by
          rw [Real.le_log_iff_exp_le hTpos]
          have := Real.exp_one_lt_d9
          linarith
        have hl16 : 1 ≤ Real.log T ^ 16 := one_le_pow₀ hlog
        have hA0 : 0 ≤ A := integral_nonneg fun ξ => norm_nonneg _
        have hI0 : 0 ≤ I₁₁ := integral_nonneg fun ξ => by positivity
        rw [ha, hb]
        have : 64 ^ 12 * (4 * π) ^ 11 * T ^ 2 * I₁₁ ≤
            64 ^ 12 * (4 * π) ^ 11 * T ^ 2 * I₁₁ * Real.log T ^ 16 :=
          le_mul_of_one_le_right (by positivity) hl16
        nlinarith

/- Twelfth moment of the tail at real part `5/7`. -/
public theorem integral_tail_pow_twelve_le :
    ∃ C T₀ : ℝ, ∀ {T : ℝ}, T₀ ≤ T → ∀ K : ℕ,
      ∫ t in T..2 * T, ‖tail (5 / 7) T (2 ^ K) t‖ ^ 12 ≤
        C * ((2 : ℝ) ^ K) ^ (-(18 / 7) : ℝ) * T ^ 2 * Real.log T ^ 16 := by
  obtain ⟨C₆, T₀, h6⟩ := integral_weighted_le
  set c₁ : ℝ := (1 - (2 : ℝ) ^ (-(3 / 14 : ℝ)))⁻¹ with hc₁
  have hr1 : (2 : ℝ) ^ (-(3 / 14 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; exact inv_nonneg.mpr (by linarith)
  set A : ℝ := ∫ ξ : ℝ, ‖𝓕 profS ξ‖ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun ξ => norm_nonneg _
  refine ⟨c₁ ^ 12 * A ^ 11 * C₆, max T₀ 1, fun {T} hT K => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  obtain ⟨hHint, hHle⟩ := h6 hT₀
  set H : ℝ → ℝ := fun t => ∫ ξ : ℝ, ‖𝓕 profS ξ‖ * ‖polynomial T (t + 2 * π * ξ)‖ ^ 12 with hH
  set m : ℝ := ((2 : ℝ) ^ K) ^ (-(3 / 14 : ℝ)) with hm
  have hm0 : 0 ≤ m := by positivity
  have hpt : ∀ t, ‖tail (5 / 7) T (2 ^ K) t‖ ^ 12 ≤ (c₁ * m) ^ 12 * A ^ 11 * H t := by
    intro t
    have h1 := norm_tail_le hT1 K t
    have havg0 : 0 ≤ avg T t := integral_nonneg fun ξ => by positivity
    calc ‖tail (5 / 7) T (2 ^ K) t‖ ^ 12 ≤ (c₁ * m * avg T t) ^ 12 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 12
      _ = (c₁ * m) ^ 12 * avg T t ^ 12 := by ring
      _ ≤ (c₁ * m) ^ 12 * (A ^ 11 * H t) :=
          mul_le_mul_of_nonneg_left (avg_pow_le (by linarith) t) (by positivity)
      _ = (c₁ * m) ^ 12 * A ^ 11 * H t := by ring
  have htc : Continuous fun t => ‖tail (5 / 7) T (2 ^ K) t‖ ^ 12 := by
    have : Continuous (tail (5 / 7) T (2 ^ K)) := by unfold tail; fun_prop
    exact this.norm.pow 12
  have hHi : IntervalIntegrable H volume T (2 * T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hHint
  have hmono := intervalIntegral.integral_mono_on (by linarith : T ≤ 2 * T)
    (htc.intervalIntegrable _ _) (hHi.const_mul ((c₁ * m) ^ 12 * A ^ 11)) (fun t _ => hpt t)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hm12 : m ^ 12 = ((2 : ℝ) ^ K) ^ (-(18 / 7) : ℝ) := by
    rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc ∫ t in T..2 * T, ‖tail (5 / 7) T (2 ^ K) t‖ ^ 12
      ≤ (c₁ * m) ^ 12 * A ^ 11 * ∫ t in T..2 * T, H t := hmono
    _ ≤ (c₁ * m) ^ 12 * A ^ 11 * (C₆ * T ^ 2 * Real.log T ^ 16) :=
        mul_le_mul_of_nonneg_left hHle (by positivity)
    _ = c₁ ^ 12 * A ^ 11 * C₆ * m ^ 12 * T ^ 2 * Real.log T ^ 16 := by ring
    _ = _ := by rw [hm12]

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
