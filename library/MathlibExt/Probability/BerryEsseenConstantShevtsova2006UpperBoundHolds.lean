/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstant
public import MathlibExt.Probability.BerryEsseenLeftCDF
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Shevtsova's 2006 Berry–Esseen bound

This module proves that the absolute constant in the Berry–Esseen inequality for independent
identically distributed summands is at most `0.7056`.

Write `l = ρ / √n` for a standardized law with third absolute moment `ρ` and `n` summands. The
proof is self-contained and has four steps.

* A trigonometric majorant of the indicator of a half-line, with Fourier support in `[-T, T]`,
  turns a bound for the difference of the characteristic functions on `(0, T)` into a uniform
  bound for the difference of the distribution functions.
* Averaging a pointwise inequality over two independent copies of the summand bounds
  `φ'(u) + u φ(u)` by `ρ u ^ 2 / 2`, where `φ` is the characteristic function of the summand. The
  inequality `cos x ≤ 1 - x ^ 2 / 2 + |x| ^ 3 / 10` bounds the modulus of `φ`.
* For `l ≤ 1 / 5` the resulting integral is bounded uniformly in `l`. For `1 / 5 ≤ l ≤ 79 / 100`
  it is bounded by step functions on a grid of mesh `1 / 25`, separately on twenty intervals of
  values of `l`, and the kernel checks the resulting inequalities between natural numbers.
* For `l ≥ 79 / 100` Cantelli's inequality suffices.

## Main definitions

* `BerryEsseenWanted.shevtsova2006UpperBound`: the statement that the constant is at most `0.7056`.

## Main results

* `BerryEsseenWanted.shevtsova2006UpperBound_holds`: the constant is at most `0.7056`.

Source: proof derived here for the bound stated in
`WantedExt.Probability.BerryEsseenConstantWanted`
(catalogue C19a, She2006 upper row (not read; unverified)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BerryEsseenModel BerryEsseenConstant Set Filter Topology

namespace BerryEsseenWanted

private lemma nonneg_of_deriv {f f' : ℝ → ℝ} {b x : ℝ} (h0 : f 0 = 0)
    (hd : ∀ y, HasDerivAt f (f' y) y) (hn : ∀ y ∈ Ioo 0 b, 0 ≤ f' y) (hx : x ∈ Icc 0 b) :
    0 ≤ f x := by
  have hm : MonotoneOn f (Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    exact hn y hy
  rw [← h0]
  exact hm (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1

/-! ### The smoothing kernel -/

private lemma hasDerivAt_sin_sub (y : ℝ) :
    HasDerivAt (fun y ↦ Real.sin y - y * Real.cos y) (y * Real.sin y) y := by
  refine ((Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (Real.hasDerivAt_cos y))).congr_deriv
    ?_
  simp

private lemma mul_cos_le_sin {y : ℝ} (hy : y ∈ Icc 0 Real.pi) : 0 ≤ Real.sin y - y * Real.cos y :=
  nonneg_of_deriv (f := fun y ↦ Real.sin y - y * Real.cos y) (by simp) hasDerivAt_sin_sub
    (fun z hz ↦ mul_nonneg hz.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hz.1.le hz.2.le)) hy

private lemma sq_mul_sin_le {y : ℝ} (hy : y ∈ Icc 0 Real.pi) :
    0 ≤ Real.sin y - y * Real.cos y - y ^ 2 * Real.sin y / 3 := by
  refine nonneg_of_deriv (f := fun y ↦ Real.sin y - y * Real.cos y - y ^ 2 * Real.sin y / 3)
    (f' := fun y ↦ y / 3 * (Real.sin y - y * Real.cos y)) (by simp) (fun z ↦ ?_)
    (fun z hz ↦ mul_nonneg (by linarith [hz.1]) (mul_cos_le_sin ⟨hz.1.le, hz.2.le⟩)) hy
  refine ((hasDerivAt_sin_sub z).sub
    ((((hasDerivAt_id z).pow 2).mul (Real.hasDerivAt_sin z)).div_const 3)).congr_deriv ?_
  simp
  ring

private lemma sin_sub_le_cube {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y ^ 3 / 3 - (Real.sin y - y * Real.cos y) := by
  refine nonneg_of_deriv (b := y) (f := fun y ↦ y ^ 3 / 3 - (Real.sin y - y * Real.cos y))
    (f' := fun y ↦ y * (y - Real.sin y)) (by simp) (fun z ↦ ?_)
    (fun z hz ↦ mul_nonneg hz.1.le (sub_nonneg.2 (Real.sin_le hz.1.le))) ⟨hy, le_rfl⟩
  refine ((((hasDerivAt_id z).pow 3).div_const 3).sub (hasDerivAt_sin_sub z)).congr_deriv ?_
  simp
  ring

/-- The positive-frequency weight of the subtracted sine term in the smoothing kernel `ker`. -/
private noncomputable def q (t : ℝ) : ℝ :=
  (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) + 1 / Real.pi

private lemma sin_pi_mul_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
    (by nlinarith [Real.pi_pos, ht.2])

private lemma q_nonneg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ q t := by
  have hs := sin_pi_mul_pos ht
  have hs' := hs.ne'
  have hp := Real.pi_pos
  have h := mul_cos_le_sin (y := Real.pi * (1 - t))
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub,
    Real.cos_pi_sub] at h
  have : q t = (Real.sin (Real.pi * t) - (Real.pi - Real.pi * t) * -Real.cos (Real.pi * t)) /
      (Real.pi * Real.sin (Real.pi * t)) := by
    unfold q
    generalize Real.sin (Real.pi * t) = s at *
    generalize Real.cos (Real.pi * t) = c at *
    field_simp
    ring
  rw [this]
  positivity

private lemma q_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    q t ≤ 1 / (Real.pi * t) - Real.pi * t * (1 - t) / 3 := by
  have hs := sin_pi_mul_pos ht
  have hp := Real.pi_pos
  have ht0 := ht.1
  have h := sq_mul_sin_le (y := Real.pi * t) ⟨by positivity, by nlinarith [ht.2]⟩
  have h2 : 1 / (Real.pi * t) - Real.pi * t * (1 - t) / 3 - q t = (1 - t) *
      (Real.sin (Real.pi * t) - Real.pi * t * Real.cos (Real.pi * t) -
        (Real.pi * t) ^ 2 * Real.sin (Real.pi * t) / 3) /
      (Real.pi * t * Real.sin (Real.pi * t)) := by
    unfold q
    field_simp
    ring
  have : 0 ≤ 1 / (Real.pi * t) - Real.pi * t * (1 - t) / 3 - q t := by
    rw [h2]
    have := sub_nonneg.2 ht.2.le
    positivity
  linarith

private lemma q_le' {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : q t ≤ 1 / (Real.pi * t) := by
  have := q_le ht
  have h : 0 ≤ Real.pi * t * (1 - t) / 3 := by
    have := sub_nonneg.2 ht.2.le
    have := ht.1
    have := Real.pi_pos
    positivity
  linarith

private lemma measurable_q : Measurable q := by
  unfold q
  fun_prop

private lemma intervalIntegrable_q_mul {s : ℝ → ℝ} {C : ℝ} (hs : Measurable s)
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1, |s t| ≤ C * t) :
    IntervalIntegrable (fun t ↦ q t * s t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := C / Real.pi) (by simp)
    (measurable_q.mul hs).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
  have hp := Real.pi_pos
  have ht0 := ht.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (q_nonneg ht)]
  calc q t * |s t| ≤ 1 / (Real.pi * t) * (C * t) :=
        mul_le_mul (q_le' ht) (hC t ht) (abs_nonneg _) (by positivity)
    _ = C / Real.pi := by field_simp

/-- The integrand of the smoothing majorant. -/
private noncomputable def ker (v t : ℝ) : ℝ :=
  (1 - t) * Real.cos (v * t) - q t * Real.sin (v * t)

private lemma abs_sin_mul_le (v : ℝ) {t : ℝ} (ht : 0 ≤ t) : |Real.sin (v * t)| ≤ |v| * t := by
  calc |Real.sin (v * t)| ≤ |v * t| := Real.abs_sin_le_abs
    _ = |v| * t := by rw [abs_mul, abs_of_nonneg ht]

private lemma intervalIntegrable_ker (v : ℝ) : IntervalIntegrable (ker v) volume 0 1 :=
  (Continuous.intervalIntegrable (by fun_prop) 0 1).sub
    (intervalIntegrable_q_mul (by fun_prop) fun _ ht ↦ abs_sin_mul_le v ht.1.le)

/-- The majorant of the indicator of the negative half-line. -/
private noncomputable def H (v : ℝ) : ℝ := 1 / 2 + ∫ t in (0 : ℝ)..1, ker v t

private lemma integral_sin_mul {w : ℝ} (hw : w ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.sin (w * t) = (1 - Real.cos w) / w := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ -Real.cos (w * t) / w) (Real.sin (w * t)) t := by
    refine (((((hasDerivAt_id t).const_mul w).cos).neg).div_const w).congr_deriv ?_
    simp
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp
  ring

private lemma integral_fejer {v : ℝ} (hv : v ≠ 0) :
    ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (v * t) = (1 - Real.cos v) / v ^ 2 := by
  have hd (t : ℝ) : HasDerivAt
      (fun t ↦ (1 - t) * Real.sin (v * t) / v - Real.cos (v * t) / v ^ 2)
      ((1 - t) * Real.cos (v * t)) t := by
    refine (((((hasDerivAt_id t).const_sub 1).mul ((hasDerivAt_id t).const_mul v).sin).div_const
      v).sub ((((hasDerivAt_id t).const_mul v).cos).div_const (v ^ 2))).congr_deriv ?_
    simp
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp
  ring

private lemma ker_sub_ker {v t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ker v t - ker (v + 2 * Real.pi) t = 2 * ((1 - t) * Real.cos (v * t)) +
      (1 / Real.pi * Real.sin ((v + 2 * Real.pi) * t) - 1 / Real.pi * Real.sin (v * t)) := by
  have hs := (sin_pi_mul_pos ht).ne'
  have e0 : (v + 2 * Real.pi) * t = v * t + 2 * (Real.pi * t) := by ring
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
  unfold ker q
  rw [e0, Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
  obtain ⟨k, hk⟩ : ∃ k, k = Real.cos (Real.pi * t) / Real.sin (Real.pi * t) := ⟨_, rfl⟩
  have hc : Real.cos (Real.pi * t) = k * Real.sin (Real.pi * t) := by
    rw [hk, div_mul_cancel₀ _ hs]
  rw [← hk, hc]
  rw [hc] at hsc
  linear_combination (2 * (1 - t) * k * Real.sin (v * t)) * hsc

private lemma H_sub_H (v : ℝ) :
    H v - H (v + 2 * Real.pi) = 2 * (∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (v * t)) +
      1 / Real.pi * ((∫ t in (0 : ℝ)..1, Real.sin ((v + 2 * Real.pi) * t)) -
        ∫ t in (0 : ℝ)..1, Real.sin (v * t)) := by
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable 0 1
  unfold H
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (intervalIntegrable_ker _)
    (intervalIntegrable_ker _), mul_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    ← intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))]
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  filter_upwards [h1] with t ht1 ht
  rw [uIoc_of_le zero_le_one] at ht
  exact ker_sub_ker ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩

private lemma H_sub_H_of_pos {v : ℝ} (hv : 0 < v) :
    H v - H (v + 2 * Real.pi) =
      (1 - Real.cos v) * (2 / v ^ 2 - 2 / (v * (v + 2 * Real.pi))) := by
  have hp := Real.pi_pos
  have hv' : v + 2 * Real.pi ≠ 0 := by positivity
  rw [H_sub_H, integral_fejer hv.ne', integral_sin_mul hv.ne', integral_sin_mul hv',
    Real.cos_add_two_pi]
  field_simp
  ring

private lemma H_zero : H 0 = 1 := by
  have : ∫ t in (0 : ℝ)..1, ker 0 t = 1 / 2 := by
    simp only [ker, zero_mul, Real.cos_zero, Real.sin_zero, mul_zero, sub_zero, mul_one]
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    norm_num
  rw [H, this]
  norm_num

private lemma H_two_pi_mul (N : ℕ) : H (2 * Real.pi * (N + 1 : ℕ)) = 0 := by
  have hp := Real.pi_pos
  induction N with
  | zero =>
    have h := H_sub_H 0
    have h2 : ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (0 * t) = 1 / 2 := by
      simp only [zero_mul, Real.cos_zero, mul_one]
      rw [intervalIntegral.integral_sub (by simp) (by simp)]
      simp
      norm_num
    rw [h2, H_zero, zero_add, integral_sin_mul (by positivity), Real.cos_two_pi] at h
    simp at h
    simp
    linarith
  | succ N ih =>
    have h := H_sub_H_of_pos (v := 2 * Real.pi * (N + 1 : ℕ)) (by positivity)
    have hc : Real.cos (2 * Real.pi * (N + 1 : ℕ)) = 1 := by
      rw [mul_comm]
      exact Real.cos_nat_mul_two_pi _
    rw [ih, hc] at h
    have e : 2 * Real.pi * (N + 1 + 1 : ℕ) = 2 * Real.pi * (N + 1 : ℕ) + 2 * Real.pi := by
      push_cast
      ring
    rw [e]
    linarith

private lemma tendsto_H (v : ℝ) :
    Tendsto (fun N : ℕ ↦ H (v + 2 * Real.pi * (N + 1 : ℕ))) atTop (𝓝 0) := by
  let a : ℝ → ℝ := fun t ↦ (1 - t) * (Real.cos (v * t) - 1) - q t * Real.sin (v * t)
  let b : ℝ → ℝ := fun t ↦ -((1 - t) * Real.sin (v * t)) - q t * (Real.cos (v * t) - 1)
  have ha : IntervalIntegrable a volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1).sub
      (intervalIntegrable_q_mul (by fun_prop) fun _ ht ↦ abs_sin_mul_le v ht.1.le)
  have hb : IntervalIntegrable b volume 0 1 := by
    refine (Continuous.intervalIntegrable (by fun_prop) 0 1).sub
      (intervalIntegrable_q_mul (C := v ^ 2 / 2) (by fun_prop) fun t ht ↦ ?_)
    have h1 := Real.one_sub_sq_div_two_le_cos (x := v * t)
    have h2 := Real.cos_le_one (v * t)
    have h3 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
    rw [abs_of_nonpos (by linarith)]
    nlinarith [sq_nonneg v, mul_le_mul_of_nonneg_left h3 (sq_nonneg v)]
  let F : ℝ → ℂ := fun t ↦ (a t : ℂ) + (b t : ℂ) * Complex.I
  have hF : IntervalIntegrable F volume 0 1 :=
    (show IntervalIntegrable (fun t ↦ (a t : ℂ)) volume 0 1 from ⟨ha.1.ofReal, ha.2.ofReal⟩).add
      ((show IntervalIntegrable (fun t ↦ (b t : ℂ)) volume 0 1 from
        ⟨hb.1.ofReal, hb.2.ofReal⟩).mul_const _)
  have hRL := (Real.tendsto_integral_exp_smul_cocompact ((Ioc (0 : ℝ) 1).indicator F)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_right atTop_le_cocompact)
  have hRL2 := (Complex.continuous_re.tendsto 0).comp (hRL.comp (tendsto_add_atTop_nat 1))
  rw [Complex.zero_re] at hRL2
  refine hRL2.congr fun N ↦ ?_
  have h0 := H_two_pi_mul N
  have key : H (v + 2 * Real.pi * (N + 1 : ℕ)) = H (v + 2 * Real.pi * (N + 1 : ℕ)) -
      H (2 * Real.pi * (N + 1 : ℕ)) := by rw [h0, sub_zero]
  rw [key]
  unfold H
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (intervalIntegrable_ker _)
    (intervalIntegrable_ker _)]
  simp only [Function.comp_apply]
  have hG : (fun t : ℝ ↦
      Real.fourierChar (-(t * ((N + 1 : ℕ) : ℝ))) • (Ioc (0 : ℝ) 1).indicator F t) =
      (Ioc (0 : ℝ) 1).indicator
        (fun t ↦ Real.fourierChar (-(t * ((N + 1 : ℕ) : ℝ))) • F t) := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht]
  rw [hG, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.fourierChar (-(t * ((N + 1 : ℕ) : ℝ))) • F t)
      volume 0 1 := by
    simp only [Circle.smul_def, smul_eq_mul]
    exact hF.continuousOn_mul (by fun_prop)
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [← hre]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, F, a, b, ker]
  rw [show (2 * Real.pi * -(t * ((N + 1 : ℕ) : ℝ)) : ℝ) = -(2 * Real.pi * (N + 1 : ℕ) * t) by ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    show (v + 2 * Real.pi * (N + 1 : ℕ)) * t = v * t + 2 * Real.pi * (N + 1 : ℕ) * t by ring,
    Real.cos_add, Real.sin_add]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

private lemma nonneg_of_antiperiodic {G : ℝ → ℝ} (h1 : ∀ v > 0, G (v + 2 * Real.pi) ≤ G v)
    {v : ℝ} (hv : 0 < v)
    (h2 : Tendsto (fun N : ℕ ↦ G (v + 2 * Real.pi * (N + 1 : ℕ))) atTop (𝓝 0)) : 0 ≤ G v := by
  have hp := Real.pi_pos
  have h (N : ℕ) : G (v + 2 * Real.pi * N) ≤ G v := by
    induction N with
    | zero => simp
    | succ N ih =>
      refine le_trans (le_of_eq_of_le ?_ (h1 (v + 2 * Real.pi * N) (by positivity))) ih
      push_cast
      ring_nf
  exact le_of_tendsto h2 (Eventually.of_forall fun N ↦ h _)

private lemma H_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ H v := by
  refine nonneg_of_antiperiodic (fun w hw ↦ ?_) hv (tendsto_H v)
  have hp := Real.pi_pos
  have h := H_sub_H_of_pos hw
  have h1 : 2 / (w * (w + 2 * Real.pi)) ≤ 2 / w ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  nlinarith [mul_nonneg (sub_nonneg.2 (Real.cos_le_one w)) (sub_nonneg.2 h1)]

private lemma H_le {v : ℝ} (hv : 0 < v) : H v ≤ 2 * ((1 - Real.cos v) / v ^ 2) := by
  have hp := Real.pi_pos
  rw [← sub_nonneg]
  refine nonneg_of_antiperiodic (G := fun v ↦ 2 * ((1 - Real.cos v) / v ^ 2) - H v)
    (fun w hw ↦ ?_) hv ?_
  · have h := H_sub_H_of_pos hw
    have h1 : 2 / (w + 2 * Real.pi) ^ 2 ≤ 2 / (w * (w + 2 * Real.pi)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have h2 := mul_nonneg (sub_nonneg.2 (Real.cos_le_one w)) (sub_nonneg.2 h1)
    simp only [Real.cos_add_two_pi]
    have e1 : 2 * ((1 - Real.cos w) / (w + 2 * Real.pi) ^ 2) =
      (1 - Real.cos w) * (2 / (w + 2 * Real.pi) ^ 2) := by ring
    have e2 : 2 * ((1 - Real.cos w) / w ^ 2) = (1 - Real.cos w) * (2 / w ^ 2) := by ring
    rw [e1, e2]
    nlinarith
  · rw [← sub_zero (0 : ℝ)]
    refine Tendsto.sub ?_ (tendsto_H v)
    have hu : Tendsto (fun N : ℕ ↦ v + 2 * Real.pi * (N + 1 : ℕ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (by positivity)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
    have h4 : Tendsto (fun x : ℝ ↦ 4 / x ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) (h4.comp hu)
    · have := Real.cos_le_one (v + 2 * Real.pi * (N + 1 : ℕ))
      have := sub_nonneg.2 this
      positivity
    · have := Real.neg_one_le_cos (v + 2 * Real.pi * (N + 1 : ℕ))
      simp only [Function.comp_apply]
      rw [← mul_div_assoc]
      gcongr
      linarith

private lemma H_add_H_neg {v : ℝ} (hv : v ≠ 0) :
    H v + H (-v) = 1 + 2 * ((1 - Real.cos v) / v ^ 2) := by
  have hf := integral_fejer hv
  unfold H
  have : (∫ t in (0 : ℝ)..1, ker v t) + ∫ t in (0 : ℝ)..1, ker (-v) t =
      ∫ t in (0 : ℝ)..1, 2 * ((1 - t) * Real.cos (v * t)) := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_ker _) (intervalIntegrable_ker _)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [ker, neg_mul, Real.cos_neg, Real.sin_neg]
    ring
  rw [intervalIntegral.integral_const_mul, hf] at this
  linarith

/-- The function `H` majorizes the indicator of `(-∞, 0]`. -/
private lemma indicator_le_H (v : ℝ) : (Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) v ≤ H v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [indicator_of_mem (by simpa using hv.le)]
    have h := H_add_H_neg hv.ne
    have h2 := H_le (neg_pos.2 hv)
    rw [Real.cos_neg, neg_sq] at h2
    linarith
  · simp [H_zero]
  · rw [indicator_of_notMem (by simpa using hv)]
    exact H_nonneg hv

/-! ### Fourier inversion for the normal distribution function -/

/-- The characteristic function of the standard normal law. -/
private noncomputable def g (t : ℝ) : ℝ := Real.exp (-t ^ 2 / 2)

private lemma g_pos (t : ℝ) : 0 < g t := Real.exp_pos _

private lemma continuous_g : Continuous g := by unfold g; fun_prop

private lemma integrable_g : Integrable g := by
  have h := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  refine h.congr (Eventually.of_forall fun t ↦ ?_)
  simp only [g]
  congr 1
  ring

private lemma integral_g : ∫ t in Ioi (0 : ℝ), g t = Real.sqrt (Real.pi / 2) := by
  have h := integral_gaussian_Ioi (1 / 2)
  have e : ∫ t in Ioi (0 : ℝ), g t = ∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2) * x ^ 2) := by
    congr 1
    ext t
    simp only [g]
    congr 1
    ring
  rw [e, h, show Real.pi / (1 / 2) = 2 ^ 2 * (Real.pi / 2) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

private lemma integral_cos_mul_g (x : ℝ) :
    1 / Real.pi * ∫ t in Ioi (0 : ℝ), Real.cos (x * t) * g t = gaussianPDFReal 0 1 x := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) x
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  have hint : Integrable
      (fun t : ℝ ↦ gaussianPDFReal 0 1 t • Complex.exp (x * t * Complex.I)) := by
    refine (integrable_gaussianPDFReal 0 1).mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · exact ((measurable_gaussianPDFReal 0 1).smul (by fun_prop)).aestronglyMeasurable
    · rw [norm_smul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
  have h2 := Complex.reCLM.integral_comp_comm hint
  rw [h] at h2
  have e1 (t : ℝ) : Complex.reCLM (gaussianPDFReal 0 1 t • Complex.exp (x * t * Complex.I)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.cos (x * |t|) * g |t|) := by
    have hc : Real.cos (x * |t|) = Real.cos (x * t) := by
      rcases abs_cases t with h | h <;> simp [h.1]
    rw [hc, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.smul_re, smul_eq_mul,
      Complex.exp_ofReal_mul_I_re]
    simp [gaussianPDFReal, g]
    ring
  have e2 : Complex.reCLM (Complex.exp (x * (0 : ℝ) * Complex.I - (1 : NNReal) * x ^ 2 / 2)) =
      g x := by
    have : (x * (0 : ℝ) * Complex.I - (1 : NNReal) * x ^ 2 / 2 : ℂ) = ((-x ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, ← Complex.ofReal_exp]
    rfl
  rw [e2] at h2
  simp_rw [e1] at h2
  rw [integral_const_mul, integral_comp_abs (f := fun t ↦ Real.cos (x * t) * g t)] at h2
  have hp : 0 < 2 * Real.pi := by positivity
  have hs := Real.mul_self_sqrt hp.le
  have e3 : gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * g x := by
    simp [gaussianPDFReal, g]
  rw [e3, ← h2, ← mul_assoc, ← mul_inv, hs]
  field_simp

private lemma abs_sin_div_le (x : ℝ) {t : ℝ} (ht : 0 < t) : |Real.sin (x * t) / t| ≤ |x| := by
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact (Real.abs_sin_le_abs).trans_eq (by rw [abs_mul, abs_of_pos ht])

private lemma integrableOn_sin_div (x : ℝ) :
    IntegrableOn (fun t ↦ Real.sin (x * t) / t * g t) (Ioi 0) := by
  refine (integrable_g.integrableOn.const_mul |x|).mono' ?_ ?_
  · exact ((by fun_prop : Measurable fun t : ℝ ↦ Real.sin (x * t) / t).mul
      continuous_g.measurable).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (g_pos t)]
    exact mul_le_mul_of_nonneg_right (abs_sin_div_le x ht) (g_pos t).le

private lemma normalCDF_eq (x : ℝ) :
    normalCDF x = 1 / 2 + 1 / Real.pi * ∫ t in Ioi (0 : ℝ), Real.sin (x * t) / t * g t := by
  have hd (y : ℝ) : HasDerivAt (fun y ↦ ∫ t in Ioi (0 : ℝ), Real.sin (y * t) / t * g t)
      (∫ t in Ioi (0 : ℝ), Real.cos (y * t) * g t) y := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := g)
      (F := fun y t ↦ Real.sin (y * t) / t * g t) (F' := fun y t ↦ Real.cos (y * t) * g t)
      univ_mem (Eventually.of_forall fun z ↦ (integrableOn_sin_div z).aestronglyMeasurable)
      (integrableOn_sin_div y) ?_ ?_ integrable_g.integrableOn ?_).2
    · exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (y * t)).mul
        continuous_g).aestronglyMeasurable
    · refine Eventually.of_forall fun t z _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (g_pos t)]
      exact mul_le_of_le_one_left (g_pos t).le (Real.abs_cos_le_one _)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht z _ ↦ ?_)
      have ht' : t ≠ 0 := (mem_Ioi.1 ht).ne'
      refine (((((hasDerivAt_id z).mul_const t).sin).div_const t).mul_const (g t)).congr_deriv ?_
      simp [ht']
  let D : ℝ → ℝ := fun y ↦ normalCDF y -
    (1 / 2 + 1 / Real.pi * ∫ t in Ioi (0 : ℝ), Real.sin (y * t) / t * g t)
  have hD (y : ℝ) : HasDerivAt D 0 y := by
    refine ((hasDerivAt_stdNormal_cdf y).sub (((hd y).const_mul (1 / Real.pi)).const_add
      (1 / 2))).congr_deriv ?_
    rw [integral_cos_mul_g, sub_self]
  have hc := is_const_of_deriv_eq_zero (fun y ↦ (hD y).differentiableAt) (fun y ↦ (hD y).deriv) x 0
  have h0 : D 0 = 0 := by
    simp [D, normalCDF, cdf_gaussianReal_zero]
  rw [h0] at hc
  simp only [D] at hc
  linarith

/-! ### The smoothing inequality -/

private lemma pi_sq_le : Real.pi ^ 2 ≤ 9.8698 := by
  nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]

private lemma sq_add_q_sq_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) ^ 2 + q t ^ 2 ≤ (1.04 / (Real.pi * t)) ^ 2 := by
  have h0 := q_nonneg ht
  have h1 := q_le ht
  have hp := Real.pi_pos
  have hP := pi_sq_le
  obtain ⟨t0, t1⟩ := ht
  have h2 : q t ^ 2 ≤ (1 / (Real.pi * t) - Real.pi * t * (1 - t) / 3) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  refine (add_le_add_right h2 _).trans ?_
  have hx : 0 < Real.pi * t := by positivity
  rw [div_pow, le_div_iff₀ (by positivity)]
  have e : ((1 - t) ^ 2 + (1 / (Real.pi * t) - Real.pi * t * (1 - t) / 3) ^ 2) *
      (Real.pi * t) ^ 2 = 1 + Real.pi ^ 2 * (t ^ 2 * (1 - t)) *
        (1 / 3 - t + Real.pi ^ 2 * (t ^ 2 * (1 - t)) / 9) := by
    field_simp
    ring
  rw [e]
  have he : 0 ≤ t ^ 2 * (1 - t) := mul_nonneg (sq_nonneg t) (by linarith)
  set P := Real.pi ^ 2
  have hP0 : 0 ≤ P := sq_nonneg _
  have hz : P * (t ^ 2 * (1 - t)) ≤ 9.8698 * (t ^ 2 * (1 - t)) := mul_le_mul_of_nonneg_right hP he
  have hz0 : 0 ≤ P * (t ^ 2 * (1 - t)) := mul_nonneg hP0 he
  set z := P * (t ^ 2 * (1 - t))
  have key : 9.8698 * (t ^ 2 * (1 - t)) *
      (1 / 3 - t + 9.8698 * (t ^ 2 * (1 - t)) / 9) ≤ 0.08 := by
    have h4 : t ^ 2 * (1 - t) ≤ t / 4 := by nlinarith [mul_nonneg t0.le (sq_nonneg (t - 1 / 2))]
    have h5 : t ^ 2 * (1 - t) * (1 / 3 - t + 9.8698 * (t ^ 2 * (1 - t)) / 9) ≤
        t ^ 2 * (1 - t) * (1 / 3 - 0.7258 * t) :=
      mul_le_mul_of_nonneg_left (by linarith) he
    have h6 : t ^ 2 * (1 - t) * (1 / 3 - 0.7258 * t) ≤ 0.0081 := by
      rcases le_total (1 / 3 - 0.7258 * t) 0 with h | h
      · nlinarith [mul_nonneg he (neg_nonneg.2 h)]
      · nlinarith [mul_nonneg (mul_nonneg t0.le h) (sq_nonneg (t - 0.287)),
          mul_nonneg h (sq_nonneg (t - 0.287)), sq_nonneg (t - 0.287),
          mul_nonneg t0.le (sq_nonneg (t - 0.287)), mul_nonneg t0.le h]
    nlinarith
  rcases le_or_gt (1 / 3 - t + z / 9) 0 with h | h
  · nlinarith [mul_nonneg hz0 (neg_nonneg.2 h)]
  · have : z * (1 / 3 - t + z / 9) ≤ 9.8698 * (t ^ 2 * (1 - t)) *
      (1 / 3 - t + 9.8698 * (t ^ 2 * (1 - t)) / 9) :=
      mul_le_mul hz (by linarith) h.le (by positivity)
    norm_num at this key ⊢
    linarith

private lemma one_div_sub_q_sq_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) ^ 2 + (1 / (Real.pi * t) - q t) ^ 2 ≤ (1 - 0.68 * t) ^ 2 := by
  have hs := sin_pi_mul_pos ht
  have hs' := hs.ne'
  have hp := Real.pi_pos
  have hP := pi_sq_le
  have hb0 : 0 ≤ 1 / (Real.pi * t) - q t := sub_nonneg.2 (q_le' ht)
  obtain ⟨t0, t1⟩ := ht
  rcases le_total t (1 / 2) with h | h
  · have hj := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith)
    have hj' : 2 * t ≤ Real.sin (Real.pi * t) := by
      calc 2 * t = 2 / Real.pi * (Real.pi * t) := by field_simp
        _ ≤ _ := hj
    have hc := sin_sub_le_cube (y := Real.pi * t) (by positivity)
    have hb : 1 / (Real.pi * t) - q t ≤ 1.645 * t * (1 - t) := by
      have e : 1 / (Real.pi * t) - q t = (1 - t) *
          ((Real.sin (Real.pi * t) - Real.pi * t * Real.cos (Real.pi * t)) /
            (Real.pi * t * Real.sin (Real.pi * t))) := by
        unfold q
        generalize Real.sin (Real.pi * t) = s at *
        generalize Real.cos (Real.pi * t) = c at *
        field_simp
        ring
      have h3 : (Real.sin (Real.pi * t) - Real.pi * t * Real.cos (Real.pi * t)) /
          (Real.pi * t * Real.sin (Real.pi * t)) ≤ 1.645 * t := by
        rw [div_le_iff₀ (by positivity)]
        have h4 : (Real.pi * t) ^ 3 / 3 ≤ 1.645 * t * (Real.pi * t * (2 * t)) := by
          have : Real.pi * Real.pi ^ 2 ≤ Real.pi * 9.8698 := mul_le_mul_of_nonneg_left hP hp.le
          have h5 : (0 : ℝ) ≤ t ^ 3 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this h5, mul_nonneg hp.le h5]
        have h6 : 1.645 * t * (Real.pi * t * (2 * t)) ≤
            1.645 * t * (Real.pi * t * Real.sin (Real.pi * t)) := by gcongr
        linarith
      rw [e]
      nlinarith
    have hb2 := pow_le_pow_left₀ hb0 hb 2
    have h7 : 2.706025 * t * (1 - t) ^ 2 ≤ 0.32 * (2 - 1.68 * t) := by
      nlinarith [sq_nonneg (t - 0.36), mul_nonneg t0.le (sq_nonneg (t - 0.36)),
        mul_nonneg t0.le (sub_nonneg.2 h)]
    nlinarith [mul_le_mul_of_nonneg_left h7 t0.le]
  · have hl := sq_mul_sin_le (y := Real.pi * (1 - t)) ⟨by nlinarith, by nlinarith⟩
    rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub,
      Real.cos_pi_sub] at hl
    have hb : 1 / (Real.pi * t) - q t ≤ 1 / (Real.pi * t) - Real.pi * (1 - t) ^ 2 / 3 := by
      have e : q t - Real.pi * (1 - t) ^ 2 / 3 = (Real.sin (Real.pi * t) -
          (Real.pi - Real.pi * t) * -Real.cos (Real.pi * t) -
          (Real.pi - Real.pi * t) ^ 2 * Real.sin (Real.pi * t) / 3) /
          (Real.pi * Real.sin (Real.pi * t)) := by
        unfold q
        generalize Real.sin (Real.pi * t) = s at *
        generalize Real.cos (Real.pi * t) = c at *
        field_simp
        ring
      have : 0 ≤ q t - Real.pi * (1 - t) ^ 2 / 3 := by rw [e]; positivity
      linarith
    have p1 := Real.pi_gt_d4
    have h3 : 1 / (Real.pi * t) ≤ 0.3184 * (1 + (1 - t) + 2 * (1 - t) ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : 1 ≤ (1 + (1 - t) + 2 * (1 - t) ^ 2) * t := by
        nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 h)]
      nlinarith
    have hb' : 1 / (Real.pi * t) - q t ≤
        0.3184 + 0.3184 * (1 - t) - 0.41 * (1 - t) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 p1.le)]
    have hb2 := pow_le_pow_left₀ hb0 hb' 2
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - t := ⟨_, rfl⟩
    have ht : t = 1 - w := by linarith
    have hw0 : 0 ≤ w := by linarith
    have hw1 : w ≤ 1 / 2 := by linarith
    rw [← hw] at hb2 ⊢
    have h8 : w ^ 2 + (0.3184 + 0.3184 * w - 0.41 * w ^ 2) ^ 2 ≤ (0.32 + 0.68 * w) ^ 2 := by
      nlinarith [mul_nonneg hw0 (sub_nonneg.2 hw1), mul_nonneg (sq_nonneg w) (sub_nonneg.2 hw1),
        mul_nonneg (pow_nonneg hw0 3) (sub_nonneg.2 hw1)]
    have h9 : 1 - 0.68 * t = 0.32 + 0.68 * w := by rw [ht]; ring
    rw [h9]
    linarith

private lemma mul_add_mul_le {a b c d r s : ℝ} (h : a ^ 2 + b ^ 2 ≤ r ^ 2)
    (k : c ^ 2 + d ^ 2 ≤ s ^ 2) (hr : 0 ≤ r) (hs : 0 ≤ s) : a * c + b * d ≤ r * s := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hr hs)
  have h1 : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  rw [mul_pow]
  exact h1.trans (mul_le_mul h k (by positivity) (sq_nonneg r))

private lemma abs_ker_le (v : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |ker v t| ≤ 1 + |v| / Real.pi := by
  have hp := Real.pi_pos
  obtain ⟨t0, t1⟩ := ht
  have h1 : |(1 - t) * Real.cos (v * t)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
    nlinarith [Real.abs_cos_le_one (v * t), abs_nonneg (Real.cos (v * t))]
  have h2 : |q t * Real.sin (v * t)| ≤ |v| / Real.pi := by
    rw [abs_mul, abs_of_nonneg (q_nonneg ⟨t0, t1⟩)]
    calc q t * |Real.sin (v * t)| ≤ 1 / (Real.pi * t) * (|v| * t) :=
          mul_le_mul (q_le' ⟨t0, t1⟩) (abs_sin_mul_le v t0.le) (abs_nonneg _) (by positivity)
      _ = |v| / Real.pi := by field_simp
  exact (abs_sub _ _).trans (add_le_add h1 h2)

section Smoothing

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private lemma integrable_ker (hν : Integrable (fun s : ℝ ↦ s) ν) (T x : ℝ) :
    Integrable (Function.uncurry fun y t ↦ ker (T * (y - x)) t)
      (ν.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hb : Integrable (fun y : ℝ ↦ 1 + |T * (y - x)| / Real.pi) ν :=
    (integrable_const _).add (((hν.sub (integrable_const x)).const_mul T).abs.div_const _)
  refine (hb.comp_fst (volume.restrict (Ioo (0 : ℝ) 1))).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (1 - p.2) * Real.cos (T * (p.1 - x) * p.2)).sub
      ((measurable_q.comp measurable_snd).mul (by fun_prop))
  · have h := (Measure.quasiMeasurePreserving_snd (μ := ν)
      (ν := volume.restrict (Ioo (0 : ℝ) 1))).ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h] with p hp
    exact abs_ker_le _ hp

private lemma H_eq (v : ℝ) : H v = 1 / 2 + ∫ t in Ioo (0 : ℝ) 1, ker v t := by
  rw [H, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma cdf_le_integral (hν : Integrable (fun s : ℝ ↦ s) ν) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    cdf ν x ≤ 1 / 2 + ∫ t in Ioo (0 : ℝ) 1, ∫ y, ker (T * (y - x)) t ∂ν := by
  have hK := integrable_ker hν T x
  rw [← integral_integral_swap hK]
  have hK' : Integrable (fun y ↦ ∫ t in Ioo (0 : ℝ) 1, ker (T * (y - x)) t) ν :=
    hK.integral_prod_left
  have hH : (fun y ↦ H (T * (y - x))) =
      fun y ↦ 1 / 2 + ∫ t in Ioo (0 : ℝ) 1, ker (T * (y - x)) t := by
    ext y
    rw [H_eq]
  have hi : Integrable (fun y ↦ H (T * (y - x))) ν := by
    rw [hH]
    exact (integrable_const _).add hK'
  have h1 : ∫ y, H (T * (y - x)) ∂ν =
      1 / 2 + ∫ y, (∫ t in Ioo (0 : ℝ) 1, ker (T * (y - x)) t) ∂ν := by
    rw [hH, integral_add (integrable_const _) hK']
    simp
  rw [← h1, cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) hi fun y ↦ ?_
  refine le_trans (le_of_eq ?_) (indicator_le_H (T * (y - x)))
  have : y ∈ Iic x ↔ T * (y - x) ∈ Iic (0 : ℝ) := by
    simp only [mem_Iic]
    constructor
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith)
    · intro h
      by_contra hc
      have := mul_pos hT (sub_pos.2 (not_le.1 hc))
      linarith
  by_cases hy : y ∈ Iic x
  · rw [indicator_of_mem hy, indicator_of_mem (this.1 hy)]
    rfl
  · rw [indicator_of_notMem hy, indicator_of_notMem (fun h ↦ hy (this.2 h))]

private lemma integral_ker (T x t : ℝ) : ∃ a b : ℝ,
    ∫ y, ker (T * (y - x)) t ∂ν = (1 - t) * a - q t * b ∧
    (a - Real.cos (x * (T * t)) * g (T * t)) ^ 2 + (b + Real.sin (x * (T * t)) * g (T * t)) ^ 2 =
      ‖charFun ν (T * t) - g (T * t)‖ ^ 2 := by
  have ic : Integrable (fun y ↦ Real.cos (T * (y - x) * t)) ν :=
    Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _)
  have is : Integrable (fun y ↦ Real.sin (T * (y - x) * t)) ν :=
    Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun _ ↦ Real.abs_sin_le_one _)
  refine ⟨∫ y, Real.cos (T * (y - x) * t) ∂ν, ∫ y, Real.sin (T * (y - x) * t) ∂ν, ?_, ?_⟩
  · unfold ker
    rw [integral_sub (ic.const_mul _) (is.const_mul _), integral_const_mul, integral_const_mul]
  · set a := ∫ y, Real.cos (T * (y - x) * t) ∂ν
    set b := ∫ y, Real.sin (T * (y - x) * t) ∂ν
    have e : (a : ℂ) + b * Complex.I =
        Complex.exp ((-(x * (T * t)) : ℝ) * Complex.I) * charFun ν (T * t) := by
      rw [charFun_apply_real, ← integral_const_mul, ← integral_complex_ofReal,
        ← integral_complex_ofReal, ← integral_mul_const, ← integral_add ic.ofReal
          (is.ofReal.mul_const _)]
      congr 1
      ext y
      rw [← Complex.exp_ofReal_mul_I, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : ((a - Real.cos (x * (T * t)) * g (T * t) : ℝ) : ℂ) +
        ((b + Real.sin (x * (T * t)) * g (T * t) : ℝ) : ℂ) * Complex.I =
        Complex.exp ((-(x * (T * t)) : ℝ) * Complex.I) * (charFun ν (T * t) - g (T * t)) := by
      rw [mul_sub, ← e, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [← Complex.normSq_add_mul_I, e2, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, Complex.normSq_eq_norm_sq]
    ring

private lemma hasDerivAt_neg_g (s : ℝ) : HasDerivAt (fun s ↦ -g s) (s * g s) s := by
  unfold g
  refine ((((hasDerivAt_id s).pow 2).neg.div_const 2).exp.neg).congr_deriv ?_
  simp
  ring

private lemma integral_linear_mul_g {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..1, (1 - 0.68 * t) * g (T * t) =
      (∫ s in (0 : ℝ)..T, g s) / T - 0.68 * (1 - g T) / T ^ 2 := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun s ↦ (1 - 0.68 * (s / T)) * g s) T
  have hg := continuous_g
  have h1 : ∫ s in (0 : ℝ)..T, s * g s = 1 - g T := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_neg_g s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [g]
    ring
  have h2 : ∫ s in (0 : ℝ)..T, (1 - 0.68 * (s / T)) * g s =
      (∫ s in (0 : ℝ)..T, g s) - 0.68 / T * (1 - g T) := by
    rw [← h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hg.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    ext s
    ring
  rw [mul_zero, mul_one, h2] at h
  have h3 (t : ℝ) : (1 - 0.68 * (T * t / T)) * g (T * t) = (1 - 0.68 * t) * g (T * t) := by
    rw [mul_div_cancel_left₀ _ hT.ne']
  simp_rw [h3] at h
  generalize ∫ t in (0 : ℝ)..1, (1 - 0.68 * t) * g (T * t) = J at h ⊢
  rw [← mul_right_inj' hT.ne', h]
  field_simp

private lemma cdf_sub_le (hν : Integrable (fun s : ℝ ↦ s) ν) {T : ℝ} (hT : 0 < T) {d : ℝ → ℝ}
    (hd : ∀ s ∈ Ioo 0 T, ‖charFun ν s - g s‖ ≤ d s)
    (hdi : IntervalIntegrable (fun s ↦ d s / s) volume 0 T) (x : ℝ) :
    cdf ν x - normalCDF x ≤ 1.04 / Real.pi * (∫ s in (0 : ℝ)..T, d s / s) +
      Real.sqrt (Real.pi / 2) / T - 0.68 * (1 - g T) / T ^ 2 := by
  have hp := Real.pi_pos
  have hg := continuous_g
  set h : ℝ → ℝ := fun s ↦ Real.sin (x * s) / s * g s with hh
  have hhi : IntegrableOn h (Ioi 0) := integrableOn_sin_div x
  have hhT : IntegrableOn h (Ioi T) := hhi.mono_set (Ioi_subset_Ioi hT.le)
  have hh0 : IntervalIntegrable h volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hhi.mono_set Ioc_subset_Ioi_self)
  have hsplit : ∫ s in Ioi (0 : ℝ), h s = (∫ s in (0 : ℝ)..T, h s) + ∫ s in Ioi T, h s :=
    (intervalIntegral.integral_interval_add_Ioi hhi hhT).symm
  have hscale (f : ℝ → ℝ) : ∫ t in (0 : ℝ)..1, T * f (T * t) = ∫ s in (0 : ℝ)..T, f s := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := f) T
    rw [mul_zero, mul_one] at this
    rw [intervalIntegral.integral_const_mul, this]
  have hscalei {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) :
      IntervalIntegrable (fun t ↦ T * f (T * t)) volume 0 1 := by
    have := (hf.comp_mul_left (c := T)).const_mul T
    simpa [hT.ne'] using this
  have hK := (integrable_ker hν T x).integral_prod_right
  have hKi : IntervalIntegrable (fun t ↦ ∫ y, ker (T * (y - x)) t ∂ν) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hK
  have h1 := cdf_le_integral hν hT x
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at h1
  have h2 := normalCDF_eq x
  rw [hsplit, ← hscale h] at h2
  have hmain : (∫ t in (0 : ℝ)..1, ((∫ y, ker (T * (y - x)) t ∂ν) -
      1 / Real.pi * (T * h (T * t)))) ≤
      ∫ t in (0 : ℝ)..1, (1.04 / Real.pi * (T * (d (T * t) / (T * t))) +
        (1 - 0.68 * t) * g (T * t)) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (hKi.sub ((hscalei hh0).const_mul _))
      (((hscalei hdi).const_mul _).add (Continuous.intervalIntegrable (by fun_prop) _ _))
      fun t ht ↦ ?_
    obtain ⟨a, b, e1, e2⟩ := integral_ker (ν := ν) T x t
    have t0 := ht.1
    have hTt : T * t ∈ Ioo 0 T := ⟨by positivity, by nlinarith [ht.2]⟩
    have hdt := hd _ hTt
    have hd0 : 0 ≤ d (T * t) := (norm_nonneg _).trans hdt
    have i1 : (1 - t) * (a - Real.cos (x * (T * t)) * g (T * t)) +
        -q t * (b + Real.sin (x * (T * t)) * g (T * t)) ≤
        1.04 / (Real.pi * t) * d (T * t) :=
      mul_add_mul_le (by rw [neg_sq]; exact sq_add_q_sq_le ht)
        (e2.le.trans (pow_le_pow_left₀ (norm_nonneg _) hdt 2)) (by positivity) hd0
    have i2 : (1 - t) * Real.cos (x * (T * t)) + (1 / (Real.pi * t) - q t) *
        -Real.sin (x * (T * t)) ≤ (1 - 0.68 * t) * 1 :=
      mul_add_mul_le (one_div_sub_q_sq_le ht) (by
        rw [neg_sq, one_pow, add_comm, Real.sin_sq_add_cos_sq]) (by linarith [ht.2]) zero_le_one
    have i3 := mul_le_mul_of_nonneg_right i2 (g_pos (T * t)).le
    have e3 : 1 / Real.pi * (T * h (T * t)) =
        1 / (Real.pi * t) * Real.sin (x * (T * t)) * g (T * t) := by
      simp only [hh]
      field_simp
    have e4 : 1.04 / Real.pi * (T * (d (T * t) / (T * t))) = 1.04 / (Real.pi * t) * d (T * t) := by
      field_simp
    rw [e1, e3, e4]
    nlinarith
  have j1 : ∫ t in (0 : ℝ)..1, 1.04 / Real.pi * (T * (d (T * t) / (T * t))) =
      1.04 / Real.pi * ∫ s in (0 : ℝ)..T, d s / s := by
    rw [intervalIntegral.integral_const_mul, hscale fun s ↦ d s / s]
  rw [intervalIntegral.integral_sub hKi ((hscalei hh0).const_mul _),
    intervalIntegral.integral_add ((hscalei hdi).const_mul _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), j1,
    intervalIntegral.integral_const_mul, integral_linear_mul_g hT] at hmain
  have htail : -(1 / Real.pi * ∫ s in Ioi T, h s) ≤ (∫ s in Ioi T, g s) / T := by
    have hb : ‖∫ s in Ioi T, h s‖ ≤ ∫ s in Ioi T, g s / T := by
      refine norm_integral_le_of_norm_le (integrable_g.integrableOn.div_const T) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
      have hs' : T < s := hs
      have hs0 : 0 < s := hT.trans hs'
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (g_pos s), abs_div, abs_of_pos hs0,
        div_mul_eq_mul_div]
      calc |Real.sin (x * s)| * g s / s ≤ 1 * g s / s := by
            gcongr
            · exact (g_pos s).le
            · exact Real.abs_sin_le_one _
        _ ≤ g s / T := by
            rw [one_mul]
            exact div_le_div_of_nonneg_left (g_pos s).le hT hs'.le
    rw [integral_div] at hb
    have h3 := neg_le_of_abs_le hb
    have h4 : 0 ≤ (∫ s in Ioi T, g s) / T :=
      div_nonneg (integral_nonneg fun s ↦ (g_pos s).le) hT.le
    have h5 : 1 / Real.pi ≤ 1 := by
      rw [div_le_one hp]
      linarith [Real.pi_gt_d4]
    have h6 : 0 ≤ 1 / Real.pi := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h6, mul_le_mul_of_nonneg_right h5 h4]
  have hgs : (∫ s in (0 : ℝ)..T, g s) / T + (∫ s in Ioi T, g s) / T =
      Real.sqrt (Real.pi / 2) / T := by
    rw [← add_div, intervalIntegral.integral_interval_add_Ioi integrable_g.integrableOn
      integrable_g.integrableOn, integral_g]
  linarith

/-- The smoothing inequality: a bound on the characteristic function gives a uniform bound. -/
private lemma abs_cdf_sub_le (hν : Integrable (fun s : ℝ ↦ s) ν) {T : ℝ} (hT : 0 < T) {d : ℝ → ℝ}
    (hd : ∀ s ∈ Ioo 0 T, ‖charFun ν s - g s‖ ≤ d s)
    (hdi : IntervalIntegrable (fun s ↦ d s / s) volume 0 T) (x : ℝ) :
    |cdf ν x - normalCDF x| ≤ 1.04 / Real.pi * (∫ s in (0 : ℝ)..T, d s / s) +
      Real.sqrt (Real.pi / 2) / T - 0.68 * (1 - g T) / T ^ 2 := by
  refine abs_le.2 ⟨?_, cdf_sub_le hν hT hd hdi x⟩
  have hm : Measurable fun s : ℝ ↦ -1 * s := by fun_prop
  have : IsProbabilityMeasure (ν.map fun s ↦ -1 * s) := inferInstance
  have hν' : Integrable (fun s : ℝ ↦ s) (ν.map fun s ↦ -1 * s) :=
    (integrable_map_measure (by fun_prop) hm.aemeasurable).2 (hν.const_mul (-1))
  have h := cdf_sub_le hν' hT (d := d) (fun s hs ↦ ?_) hdi (-x)
  · have h1 : normalCDF (-x) = 1 - normalCDF x := cdf_gaussianReal_neg x
    have h2 : 1 - cdf ν x ≤ cdf (ν.map fun s ↦ -1 * s) (-x) := by
      rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic,
        ← probReal_compl_eq_one_sub measurableSet_Iic]
      refine measureReal_mono fun s hs ↦ ?_
      simp only [mem_compl_iff, mem_Iic, not_le, mem_preimage] at hs ⊢
      linarith
    linarith
  · rw [charFun_map_mul, neg_one_mul, charFun_neg]
    refine le_trans (le_of_eq ?_) (hd s hs)
    rw [← Complex.norm_conj (charFun ν s - g s), map_sub, Complex.conj_ofReal]

end Smoothing

/-! ### Characteristic-function estimates -/

private lemma norm_sq_exp_sub (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖ ^ 2 =
      2 - 2 * Real.cos x + x ^ 2 - 2 * x * Real.sin x := by
  have : Complex.exp (x * Complex.I) - 1 - x * Complex.I =
      ((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x - x : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]
    push_cast
    ring
  rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linear_combination Real.sin_sq_add_cos_sq x

private lemma norm_exp_sub_one_sub_le (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖ ≤ x ^ 2 / 2 := by
  have key (y : ℝ) (hy : 0 ≤ y) :
      0 ≤ y ^ 4 / 4 - (2 - 2 * Real.cos y + y ^ 2 - 2 * y * Real.sin y) := by
    refine nonneg_of_deriv (b := y)
      (f := fun y ↦ y ^ 4 / 4 - (2 - 2 * Real.cos y + y ^ 2 - 2 * y * Real.sin y))
      (f' := fun y ↦ y * (y ^ 2 - 2 * (1 - Real.cos y))) (by simp) (fun z ↦ ?_)
      (fun z hz ↦ mul_nonneg hz.1.le ?_) ⟨hy, le_rfl⟩
    · refine ((((hasDerivAt_id z).pow 4).div_const 4).sub
        (((((Real.hasDerivAt_cos z).const_mul 2).const_sub 2).add ((hasDerivAt_id z).pow 2)).sub
          (((hasDerivAt_id z).const_mul 2).mul (Real.hasDerivAt_sin z)))).congr_deriv ?_
      simp
      ring
    · linarith [Real.one_sub_sq_div_two_le_cos (x := z)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_exp_sub]
  have h := key |x| (abs_nonneg x)
  have h4 : |x| ^ 4 = x ^ 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h4, sq_abs, Real.cos_abs] at h
  have hs : |x| * Real.sin |x| = x * Real.sin x := by
    rcases abs_cases x with h | h
    · rw [h.1]
    · rw [h.1]
      simp
  nlinarith

private lemma norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * (a - b : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma norm_exp_sub_exp_sub_le (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) -
      (a - b : ℝ) * Complex.I * Complex.exp (b * Complex.I)‖ ≤ (a - b) ^ 2 / 2 := by
  have h : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) -
      (a - b : ℝ) * Complex.I * Complex.exp (b * Complex.I) = Complex.exp (b * Complex.I) *
        (Complex.exp ((a - b : ℝ) * Complex.I) - 1 - (a - b : ℝ) * Complex.I) := by
    rw [mul_sub, mul_sub, ← Complex.exp_add, mul_one]
    congr 1
    · congr 2
      push_cast
      ring
    · ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_sub_one_sub_le _

/-- The antisymmetric two-point factor whose `(Y - Z)`-weighted expectation gives the zero-bias
defect as `(i / 2) * E[(Y - Z) * P(u * Y, u * Z)]`. -/
private noncomputable def P (a b : ℝ) : ℂ :=
  Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) +
    b * Complex.I * Complex.exp (a * Complex.I) - a * Complex.I * Complex.exp (b * Complex.I)

private lemma norm_P_le {a b : ℝ} (hab : b ≤ a) : ‖P a b‖ ≤ (a * |a| - b * |b|) / 2 := by
  have h1 := norm_exp_sub_exp_le a b
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h1
  rcases le_total 0 b with hb | hb
  · have ha := hb.trans hab
    have e : P a b = (Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) -
        (a - b : ℝ) * Complex.I * Complex.exp (b * Complex.I)) +
        b * Complex.I * (Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)) := by
      unfold P
      push_cast
      ring
    rw [e, abs_of_nonneg ha, abs_of_nonneg hb]
    refine (norm_add_le _ _).trans ?_
    have h2 := norm_exp_sub_exp_sub_le a b
    have h3 : ‖(b : ℂ) * Complex.I * (Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I))‖ ≤
        b * (a - b) := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left h1 hb
    nlinarith
  rcases le_total a 0 with ha | ha
  · have e : P a b = -(Complex.exp (b * Complex.I) - Complex.exp (a * Complex.I) -
        (b - a : ℝ) * Complex.I * Complex.exp (a * Complex.I)) +
        a * Complex.I * (Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)) := by
      unfold P
      push_cast
      ring
    rw [e, abs_of_nonpos ha, abs_of_nonpos hb]
    refine (norm_add_le _ _).trans ?_
    have h2 := norm_exp_sub_exp_sub_le b a
    have h3 : ‖(a : ℂ) * Complex.I * (Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I))‖ ≤
        -a * (a - b) := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos ha]
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    rw [norm_neg]
    nlinarith
  · have e : P a b = Complex.exp (b * Complex.I) *
          (Complex.exp (a * Complex.I) - 1 - a * Complex.I) -
        Complex.exp (a * Complex.I) * (Complex.exp (b * Complex.I) - 1 - b * Complex.I) := by
      unfold P
      ring
    rw [e, abs_of_nonneg ha, abs_of_nonpos hb]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    have h2 := norm_exp_sub_one_sub_le a
    have h3 := norm_exp_sub_one_sub_le b
    nlinarith

private lemma norm_mul_P_le {u : ℝ} (hu : 0 ≤ u) (y z : ℝ) :
    ‖((y - z : ℝ) : ℂ) * P (u * y) (u * z)‖ ≤ u ^ 2 / 2 * ((y - z) * (y * |y| - z * |z|)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have ab (w : ℝ) : |u * w| = u * |w| := by rw [abs_mul, abs_of_nonneg hu]
  rcases le_total z y with h | h
  · have h1 := norm_P_le (mul_le_mul_of_nonneg_left h hu)
    rw [ab, ab] at h1
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    calc _ ≤ (y - z) * ((u * y * (u * |y|) - u * z * (u * |z|)) / 2) :=
          mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h)
      _ = _ := by ring
  · have h1 := norm_P_le (mul_le_mul_of_nonneg_left h hu)
    rw [ab, ab] at h1
    have hs : P (u * y) (u * z) = -P (u * z) (u * y) := by unfold P; ring
    rw [abs_of_nonpos (sub_nonpos.2 h), hs, norm_neg]
    calc _ ≤ -(y - z) * ((u * z * (u * |z|) - u * y * (u * |y|)) / 2) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := by ring

private lemma cos_le_cubic (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + |x| ^ 3 / 10 := by
  rw [← Real.cos_abs, ← sq_abs]
  have hx := abs_nonneg x
  generalize |x| = y at *
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  rcases le_total y 2 with h | h
  · have h1 : Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
      have h2 := nonneg_of_deriv (b := y) (x := y)
        (f := fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
        (f' := fun y ↦ -y + y ^ 3 / 6 + Real.sin y) (by simp) (fun z ↦ ?_) (fun z hz ↦ ?_)
        ⟨hx, le_rfl⟩
      · linarith
      · refine ((((((hasDerivAt_id z).pow 2).div_const 2).const_sub 1).add
          (((hasDerivAt_id z).pow 4).div_const 24)).sub (Real.hasDerivAt_cos z)).congr_deriv ?_
        simp
        ring
      · have h3 := (abs_le.1 (Real.abs_sub_sin_le z)).2
        rw [abs_of_pos hz.1] at h3
        linarith
    nlinarith [mul_nonneg (pow_nonneg hx 3) (sub_nonneg.2 h)]
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := y - Real.pi)
    rw [Real.cos_sub_pi] at h1
    have h2 : 0 ≤ (y - 4.135) ^ 2 * (y - 1.73) := mul_nonneg (sq_nonneg _) (by linarith)
    have h3 := mul_nonneg hx (sub_nonneg.2 p1.le)
    have h4 : Real.pi ^ 2 ≤ 9.8698 := by nlinarith
    nlinarith

section Moments

variable {μ : Measure ℝ}

private lemma int_id (hμ : IsStandardizedLaw μ) : Integrable (fun x : ℝ ↦ x) μ := by
  have := hμ.probability
  exact hμ.third_moment.integrable (by norm_num)

private lemma int_sq (hμ : IsStandardizedLaw μ) : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  have := hμ.probability
  exact (hμ.third_moment.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)).integrable_sq

private lemma int_mul_abs (hμ : IsStandardizedLaw μ) : Integrable (fun x : ℝ ↦ x * |x|) μ := by
  refine (int_sq hμ).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_mul_abs_self, sq]

private lemma integral_sq (hμ : IsStandardizedLaw μ) : ∫ x, x ^ 2 ∂μ = 1 := by
  have h := variance_of_integral_eq_zero (X := id) (μ := μ) aemeasurable_id (by
    simpa using hμ.mean_zero)
  rw [hμ.variance_one] at h
  simpa using h.symm

private lemma int_exp (hμ : IsStandardizedLaw μ) (u : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((u * x : ℝ) * Complex.I)) μ := by
  have := hμ.probability
  refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

private lemma int_mul_exp (hμ : IsStandardizedLaw μ) (u : ℝ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) * Complex.exp ((u * x : ℝ) * Complex.I)) μ := by
  refine (int_id hμ).mono (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

private lemma charFun_eq (u : ℝ) :
    charFun μ u = ∫ x, Complex.exp ((u * x : ℝ) * Complex.I) ∂μ := by
  rw [charFun_apply_real]
  push_cast
  rfl

private lemma hasDerivAt_charFun (hμ : IsStandardizedLaw μ) (u : ℝ) :
    HasDerivAt (charFun μ)
      (Complex.I * ∫ x, (x : ℂ) * Complex.exp ((u * x : ℝ) * Complex.I) ∂μ) u := by
  have := hμ.probability
  have hm : MemLp id (1 : ℕ) μ := hμ.third_moment.mono_exponent (by norm_num)
  have hd : DifferentiableAt ℝ (charFun μ) u :=
    ((contDiff_charFun hm).differentiable (by norm_num)) u
  have h := iteratedDeriv_charFun (t := u) hm
  rw [iteratedDeriv_one] at h
  refine hd.hasDerivAt.congr_deriv ?_
  rw [h]
  simp

/-- An integrable function together with the value of its integral. -/
private def HI {E : Type*} [RCLike E] (μ : Measure ℝ) (f : ℝ → E) (c : E) : Prop :=
  Integrable f μ ∧ ∫ x, f x ∂μ = c

private lemma HI.add {E : Type*} [RCLike E] {f g : ℝ → E} {a b : E} (hf : HI μ f a)
    (hg : HI μ g b) : HI μ (fun x ↦ f x + g x) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private lemma HI.sub {E : Type*} [RCLike E] {f g : ℝ → E} {a b : E} (hf : HI μ f a)
    (hg : HI μ g b) : HI μ (fun x ↦ f x - g x) (a - b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private lemma HI.mul {E : Type*} [RCLike E] {f : ℝ → E} {a : E} (c : E) (hf : HI μ f a) :
    HI μ (fun x ↦ c * f x) (c * a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

private lemma HI.const {E : Type*} [RCLike E] [IsProbabilityMeasure μ] (c : E) :
    HI μ (fun _ ↦ c) c := ⟨integrable_const c, by simp⟩

private lemma HI.congr {E : Type*} [RCLike E] {f g : ℝ → E} {a b : E} (hf : HI μ f a)
    (h : ∀ x, g x = f x) (hab : a = b) : HI μ g b := by
  rw [funext h, ← hab]
  exact hf

private lemma hi_ofReal {f : ℝ → ℝ} {a : ℝ} (hf : HI μ f a) : HI μ (fun x ↦ (f x : ℂ)) (a : ℂ) :=
  ⟨hf.1.ofReal, by rw [integral_complex_ofReal, hf.2]⟩

private lemma hi_id (hμ : IsStandardizedLaw μ) : HI μ (fun x : ℝ ↦ x) 0 := ⟨int_id hμ, hμ.mean_zero⟩

private lemma hi_sq (hμ : IsStandardizedLaw μ) : HI μ (fun x : ℝ ↦ x ^ 2) 1 :=
  ⟨int_sq hμ, integral_sq hμ⟩

private lemma hi_cube (hμ : IsStandardizedLaw μ) : HI μ (fun x : ℝ ↦ |x| ^ 3) (thirdMoment μ) :=
  ⟨thirdMoment_integrable hμ, rfl⟩

private lemma hi_exp (hμ : IsStandardizedLaw μ) (u : ℝ) :
    HI μ (fun x : ℝ ↦ Complex.exp ((u * x : ℝ) * Complex.I)) (charFun μ u) :=
  ⟨int_exp hμ u, (charFun_eq u).symm⟩

/-- The integral over one copy of the zero-bias kernel. -/
private lemma hi_inner (hμ : IsStandardizedLaw μ) (u y : ℝ) {A : ℂ}
    (hA : HI μ (fun x : ℝ ↦ (x : ℂ) * Complex.exp ((u * x : ℝ) * Complex.I)) A) :
    HI μ (fun z : ℝ ↦ ((y - z : ℝ) : ℂ) * P (u * y) (u * z))
      ((y - Complex.I * u) * Complex.exp ((u * y : ℝ) * Complex.I) -
        (y + Complex.I * u * y ^ 2) * charFun μ u + (1 + Complex.I * u * y) * A) := by
  have := hμ.probability
  set E := Complex.exp ((u * y : ℝ) * Complex.I) with hE
  refine (((((HI.const ((y : ℂ) * E)).add ((hi_ofReal (hi_id hμ)).mul
    (Complex.I * u * y * E - E))).sub ((hi_ofReal (hi_sq hμ)).mul (Complex.I * u * E))).sub
    ((hi_exp hμ u).mul (y + Complex.I * u * y ^ 2))).add
    (hA.mul (1 + Complex.I * u * y))).congr (fun z ↦ ?_) ?_
  · rw [P, ← hE]
    push_cast
    ring
  · push_cast
    ring

private lemma hi_inner_bound (hμ : IsStandardizedLaw μ) (y : ℝ) {m : ℝ}
    (hm : HI μ (fun z ↦ z * |z|) m) :
    HI μ (fun z ↦ (y - z) * (y * |y| - z * |z|)) (|y| ^ 3 - m * y + thirdMoment μ) := by
  have := hμ.probability
  refine ((((HI.const (|y| ^ 3)).sub ((hi_id hμ).mul (y * |y|))).sub (hm.mul y)).add
    (hi_cube hμ)).congr (fun z ↦ ?_) (by ring)
  have h1 : |y| ^ 3 = y * (y * |y|) := by rw [pow_succ, sq_abs]; ring
  have h2 : |z| ^ 3 = z * (z * |z|) := by rw [pow_succ, sq_abs]; ring
  rw [h1, h2]
  ring

/-- The zero-bias estimate for the characteristic function of a standardized law. -/
private lemma norm_deriv_add_le (hμ : IsStandardizedLaw μ) {u : ℝ} (hu : 0 ≤ u) :
    ‖(Complex.I * ∫ x, (x : ℂ) * Complex.exp ((u * x : ℝ) * Complex.I) ∂μ) + u * charFun μ u‖ ≤
      thirdMoment μ * u ^ 2 / 2 := by
  have := hμ.probability
  obtain ⟨A, hA⟩ : ∃ A, HI μ (fun x : ℝ ↦ (x : ℂ) * Complex.exp ((u * x : ℝ) * Complex.I)) A :=
    ⟨_, int_mul_exp hμ u, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, HI μ (fun z ↦ z * |z|) m := ⟨_, int_mul_abs hμ, rfl⟩
  rw [hA.2]
  have hL : HI μ (fun y : ℝ ↦ ∫ z, ((y - z : ℝ) : ℂ) * P (u * y) (u * z) ∂μ)
      (2 * (A - Complex.I * u * charFun μ u)) := by
    refine ((((hA.sub ((hi_exp hμ u).mul (Complex.I * u))).add (HI.const A)).add
      ((hi_ofReal (hi_id hμ)).mul (Complex.I * u * A - charFun μ u))).sub
      ((hi_ofReal (hi_sq hμ)).mul (Complex.I * u * charFun μ u))).congr (fun y ↦ ?_) ?_
    · rw [(hi_inner hμ u y hA).2]
      push_cast
      ring
    · push_cast
      ring
  have hR : HI μ (fun y ↦ u ^ 2 / 2 * (|y| ^ 3 - m * y + thirdMoment μ))
      (u ^ 2 / 2 * (thirdMoment μ - m * 0 + thirdMoment μ)) :=
    (((hi_cube hμ).sub ((hi_id hμ).mul m)).add (HI.const _)).mul _
  have hin (y : ℝ) : ‖∫ z, ((y - z : ℝ) : ℂ) * P (u * y) (u * z) ∂μ‖ ≤
      u ^ 2 / 2 * (|y| ^ 3 - m * y + thirdMoment μ) := by
    have h := (hi_inner_bound hμ y hm).mul (u ^ 2 / 2)
    rw [← h.2]
    exact norm_integral_le_of_norm_le h.1 (Eventually.of_forall fun z ↦ norm_mul_P_le hu y z)
  have hout := norm_integral_le_of_norm_le hR.1 (Eventually.of_forall hin)
  rw [hL.2, hR.2, norm_mul, Complex.norm_two] at hout
  have hfin : Complex.I * A + u * charFun μ u = Complex.I * (A - Complex.I * u * charFun μ u) := by
    linear_combination ((u : ℂ) * charFun μ u) * Complex.I_sq
  rw [hfin, norm_mul, Complex.norm_I, one_mul]
  linarith

private lemma integral_abs_le (hμ : IsStandardizedLaw μ) : ∫ x, |x| ∂μ ≤ 1 := by
  have := hμ.probability
  have h : ∫ x, |x| ∂μ ≤ ∫ x, (x ^ 2 + 1) / 2 ∂μ := by
    refine integral_mono (int_id hμ).abs (((int_sq hμ).add (integrable_const 1)).div_const 2)
      fun x ↦ ?_
    simp only
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  rw [integral_div, integral_add (int_sq hμ) (integrable_const 1), integral_sq hμ] at h
  simpa using h

/-- The modulus estimate for the characteristic function of a standardized law. -/
private lemma norm_sq_charFun_le (hμ : IsStandardizedLaw μ) {u : ℝ} (hu : 0 ≤ u) :
    ‖charFun μ u‖ ^ 2 ≤ 1 - u ^ 2 + (thirdMoment μ + 1) * u ^ 3 / 5 := by
  have := hμ.probability
  have ii (f : ℝ → ℝ) (hf : Measurable f) (h : ∀ x, |f x| ≤ 1) : Integrable f μ :=
    Integrable.of_bound (C := 1) hf.aestronglyMeasurable (Eventually.of_forall h)
  have ic := ii (fun x ↦ Real.cos (u * x)) (by fun_prop) fun x ↦ Real.abs_cos_le_one _
  have is := ii (fun x ↦ Real.sin (u * x)) (by fun_prop) fun x ↦ Real.abs_sin_le_one _
  set c := ∫ x, Real.cos (u * x) ∂μ
  set s := ∫ x, Real.sin (u * x) ∂μ
  have hcf : charFun μ u = (c : ℂ) + (s : ℂ) * Complex.I := by
    rw [charFun_eq]
    simp_rw [Complex.exp_ofReal_mul_I]
    rw [integral_add ic.ofReal (is.ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
  rw [hcf, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  obtain ⟨m, hm⟩ : ∃ m, HI μ (fun z ↦ z * |z|) m := ⟨_, int_mul_abs hμ, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, HI μ (fun z ↦ |z|) a := ⟨_, (int_id hμ).abs, rfl⟩
  have ha1 : a ≤ 1 := ha.2 ▸ integral_abs_le hμ
  have hin (y : ℝ) : Real.cos (u * y) * c + Real.sin (u * y) * s ≤
      ((((1 + u ^ 3 / 10 * thirdMoment μ - u ^ 2 / 2) + (u ^ 3 / 10 * a - u ^ 2 / 2) * y ^ 2) +
        u ^ 3 / 10 * |y| ^ 3) + u ^ 3 / 10 * |y|) - u ^ 3 / 5 * m * y := by
    have e : Real.cos (u * y) * c + Real.sin (u * y) * s = ∫ z, Real.cos (u * (y - z)) ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (ic.const_mul _) (is.const_mul _)]
      congr 1
      ext z
      rw [mul_sub, Real.cos_sub]
    have hb := (((((HI.const (1 - u ^ 2 / 2 * y ^ 2 + u ^ 3 / 10 * |y| ^ 3)).add
      ((hi_id hμ).mul (u ^ 2 * y - u ^ 3 / 5 * (y * |y|)))).add
      ((hi_sq hμ).mul (u ^ 3 / 10 * |y| - u ^ 2 / 2))).add
      ((hi_cube hμ).mul (u ^ 3 / 10))).add (ha.mul (u ^ 3 / 10 * y ^ 2))).sub
      (hm.mul (u ^ 3 / 5 * y))
    rw [e]
    refine (integral_mono (ii _ (by fun_prop) fun x ↦ Real.abs_cos_le_one _) hb.1
      fun z ↦ ?_).trans (le_of_eq (hb.2.trans (by ring)))
    simp only
    refine (cos_le_cubic _).trans ?_
    have hc : |y - z| ^ 3 ≤ |y| ^ 3 + |z| ^ 3 + |y| * z ^ 2 + |z| * y ^ 2 -
        2 * (y * |y|) * z - 2 * (z * |z|) * y := by
      have h1 : |y - z| ≤ |y| + |z| := abs_sub _ _
      have h2 : |y - z| ^ 3 = |y - z| * (y - z) ^ 2 := by rw [pow_succ', sq_abs]
      have h3 : |y| ^ 3 = |y| * y ^ 2 := by rw [pow_succ', sq_abs]
      have h4 : |z| ^ 3 = |z| * z ^ 2 := by rw [pow_succ', sq_abs]
      rw [h2, h3, h4]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (y - z))]
    rw [abs_mul, abs_of_nonneg hu, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hc (pow_nonneg hu 3)]
  have hout := (((((HI.const (1 + u ^ 3 / 10 * thirdMoment μ - u ^ 2 / 2)).add
    ((hi_sq hμ).mul (u ^ 3 / 10 * a - u ^ 2 / 2))).add ((hi_cube hμ).mul (u ^ 3 / 10))).add
    (ha.mul (u ^ 3 / 10))).sub ((hi_id hμ).mul (u ^ 3 / 5 * m)))
  have hl : HI μ (fun y ↦ Real.cos (u * y) * c + Real.sin (u * y) * s) (c * c + s * s) :=
    ((HI.mul c ⟨ic, rfl⟩).add (HI.mul s ⟨is, rfl⟩)).congr (fun y ↦ by ring) rfl
  have h := integral_mono hl.1 hout.1 hin
  rw [hl.2, hout.2] at h
  nlinarith [mul_le_mul_of_nonneg_left ha1 (pow_nonneg hu 3)]

end Moments

/-! ### Powers of the characteristic function -/

/-- The exponent in the Gaussian-type bounds. -/
private noncomputable def ex (m t : ℝ) : ℝ := t ^ 2 / 2 - m * t ^ 3 / 10

section Power

variable {μ : Measure ℝ}

private lemma charFun_normalizedLaw (hμ : IsStandardizedLaw μ) (n : ℕ+) (t : ℝ) :
    charFun (normalizedLaw μ n) t = charFun μ ((Real.sqrt n.1)⁻¹ * t) ^ n.1 := by
  have := iidLaw_probability hμ
  have h := charFun_inv_sqrt_mul_sum (P := iidLaw μ) (X := fun i ω ↦ ω i) (iidLaw_independent hμ)
    (fun i ↦ (iidLaw_identDistrib hμ i).trans (iidLaw_identDistrib hμ 0).symm) (n := n.1) (t := t)
  rw [iidLaw_map_eval hμ] at h
  rw [← h, normalizedLaw]
  congr 2
  ext ω
  rw [normalizedSum, div_eq_inv_mul]

private lemma norm_charFun_pow_le (hμ : IsStandardizedLaw μ) (n : ℕ+) (k : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : ‖charFun μ ((Real.sqrt n.1)⁻¹ * t)‖ ^ k ≤
      Real.exp (-(k / n.1 : ℝ) *
        ex (thirdMoment μ / Real.sqrt n.1 + 1 / Real.sqrt n.1) t) := by
  have hn : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have hr := Real.sqrt_pos.2 hn
  have hr2 := Real.sq_sqrt hn.le
  set r := Real.sqrt n.1
  have hu : 0 ≤ r⁻¹ * t := by positivity
  have h := norm_sq_charFun_le hμ hu
  set y := (r⁻¹ * t) ^ 2 - (thirdMoment μ + 1) * (r⁻¹ * t) ^ 3 / 5 with hy
  have h1 : ‖charFun μ (r⁻¹ * t)‖ ≤ Real.exp (-y / 2) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [← Real.exp_nat_mul]
    have := Real.add_one_le_exp (-y)
    rw [show ((2 : ℕ) : ℝ) * (-y / 2) = -y by push_cast; ring]
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 k).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  rw [hy, ex, ← hr2]
  field_simp
  ring

/-- The distance between the characteristic functions of the normalized and normal laws. -/
private lemma norm_charFun_sub_le (hμ : IsStandardizedLaw μ) (n : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ‖charFun (normalizedLaw μ n) t - g t‖ ≤
      thirdMoment μ / Real.sqrt n.1 * t ^ 3 / 6 * Real.exp (-(1 - 1 / n.1 : ℝ) *
        ex (thirdMoment μ / Real.sqrt n.1 + 1 / Real.sqrt n.1) t) := by
  have hμp := hμ.probability
  have hn : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have hn1 : (1 : ℝ) ≤ n.1 := by exact_mod_cast n.2
  have hr := Real.sqrt_pos.2 hn
  have hr2 := Real.sq_sqrt hn.le
  have hpow (s : ℝ) (hs : 0 ≤ s) := norm_charFun_pow_le hμ n (n.1 - 1) hs
  have hrho := thirdMoment_nonnegative μ
  rw [charFun_normalizedLaw hμ]
  set r := Real.sqrt n.1
  set m := thirdMoment μ / r + 1 / r with hm
  have hm0 : 0 ≤ m := by positivity
  have hc : (((n.1 - 1 : ℕ) : ℝ) / n.1) = 1 - 1 / n.1 := by
    rw [Nat.cast_sub n.2]
    field_simp
    simp
  rw [hc] at hpow
  set c : ℝ := 1 - 1 / n.1 with hcdef
  have hc0 : 0 ≤ c := sub_nonneg.2 (by rw [div_le_one hn]; exact hn1)
  have hc1 : c ≤ 1 := by
    have : 0 ≤ 1 / (n.1 : ℝ) := by positivity
    linarith
  let A : ℝ → ℂ := fun u ↦ ∫ x, (x : ℂ) * Complex.exp ((u * x : ℝ) * Complex.I) ∂μ
  let φ := charFun μ
  let D : ℝ → ℂ := fun s ↦ φ (r⁻¹ * s) ^ n.1 * (Real.exp (s ^ 2 / 2) : ℂ) - 1
  let D' : ℝ → ℂ := fun s ↦ (Real.exp (s ^ 2 / 2) : ℂ) * φ (r⁻¹ * s) ^ (n.1 - 1) * r *
    (Complex.I * A (r⁻¹ * s) + (r⁻¹ * s : ℝ) * φ (r⁻¹ * s))
  have hD (s : ℝ) : HasDerivAt D (D' s) s := by
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (r⁻¹ * s)) (r⁻¹ • (Complex.I * A (r⁻¹ * s))) s :=
      (hasDerivAt_charFun hμ (r⁻¹ * s)).scomp s (by
        simpa using (hasDerivAt_id s).const_mul r⁻¹)
    have h2 : HasDerivAt (fun s : ℝ ↦ (Real.exp (s ^ 2 / 2) : ℂ))
        ((Real.exp (s ^ 2 / 2) * s : ℝ) : ℂ) s := by
      refine HasDerivAt.ofReal_comp (((((hasDerivAt_id s).pow 2).div_const 2).exp).congr_deriv ?_)
      simp
    refine (((h1.pow n.1).mul h2).sub_const 1).congr_deriv ?_
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hr2c : (r : ℂ) ^ 2 = (n.1 : ℂ) := by exact_mod_cast hr2
    have hp : φ (r⁻¹ * s) ^ n.1 = φ (r⁻¹ * s) ^ (n.1 - 1) * φ (r⁻¹ * s) := by
      rw [← pow_succ, Nat.sub_add_cancel n.2]
    simp only [D', Pi.pow_apply]
    rw [hp, ← hr2c, Complex.real_smul]
    push_cast
    field_simp
  let W := Real.exp (t ^ 2 / 2 - c * ex m t)
  have hbound (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖D' s‖ ≤ W * (thirdMoment μ / r) * s ^ 2 / 2 := by
    have hu : 0 ≤ r⁻¹ * s := mul_nonneg (by positivity) hs.1
    have h1 := norm_deriv_add_le hμ hu
    have h2 := hpow s hs.1
    have h3 : Real.exp (s ^ 2 / 2) * Real.exp (-c * ex m s) ≤ W := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have a1 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.1 hs.2.le 2
      have a2 : s ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hs.1 hs.2.le 3
      have a3 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 hc1)
      have a4 := mul_le_mul_of_nonneg_left a2 (mul_nonneg hc0 hm0)
      unfold ex
      nlinarith
    simp only [D']
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos hr]
    calc Real.exp (s ^ 2 / 2) * ‖φ (r⁻¹ * s)‖ ^ (n.1 - 1) * r *
          ‖Complex.I * A (r⁻¹ * s) + (r⁻¹ * s : ℝ) * φ (r⁻¹ * s)‖
        ≤ Real.exp (s ^ 2 / 2) * Real.exp (-c * ex m s) * r *
          (thirdMoment μ * (r⁻¹ * s) ^ 2 / 2) := by
          refine mul_le_mul ?_ h1 (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hr.le
      _ ≤ W * r * (thirdMoment μ * (r⁻¹ * s) ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hr.le) ?_
          positivity
      _ = W * (thirdMoment μ / r) * s ^ 2 / 2 := by
          field_simp
  have hB (s : ℝ) : HasDerivAt (fun s ↦ W * (thirdMoment μ / r) * s ^ 3 / 6)
      (W * (thirdMoment μ / r) * s ^ 2 / 2) s := by
    refine ((((hasDerivAt_id s).pow 3).const_mul (W * (thirdMoment μ / r))).div_const
      6).congr_deriv ?_
    simp
    ring
  have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t) (f := D)
    (fun s _ ↦ (hD s).continuousAt.continuousWithinAt) (fun s _ ↦ (hD s).hasDerivWithinAt)
    (by simp [D, φ]) hB hbound (right_mem_Icc.2 ht)
  have he : charFun μ (r⁻¹ * t) ^ n.1 - g t = (g t : ℂ) * D t := by
    have : (g t : ℂ) * (Real.exp (t ^ 2 / 2) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, g, ← Real.exp_add]
      norm_num [neg_div]
    simp only [D]
    linear_combination (-(charFun μ (r⁻¹ * t) ^ n.1)) * this
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (g_pos t)]
  refine (mul_le_mul_of_nonneg_left hfin (g_pos t).le).trans (le_of_eq ?_)
  have hW : g t * W = Real.exp (-c * ex m t) := by
    simp only [g, W]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hW]
  ring

end Power

/-! ### Certified upper bounds for exponentials and step functions -/

/-- An integer upper bound for `10 ^ 8 * exp (-X / 10 ^ 8)`. -/
private def E (X : ℕ) : ℕ :=
  (24 * (10 ^ 8) ^ 5 / (24 * (10 ^ 8) ^ 4 + 24 * (10 ^ 8) ^ 3 * (X / 8) +
    12 * (10 ^ 8) ^ 2 * (X / 8) ^ 2 + 4 * 10 ^ 8 * (X / 8) ^ 3 + (X / 8) ^ 4) + 1) ^ 8 /
      (10 ^ 8) ^ 7 + 1

private lemma exp_neg_le {X : ℕ} {r : ℝ} (h : (X : ℝ) / 10 ^ 8 ≤ r) :
    Real.exp (-r) ≤ E X / 10 ^ 8 := by
  have hy8 : ((X / 8 : ℕ) : ℝ) * 8 ≤ X := by exact_mod_cast Nat.div_mul_le_self X 8
  unfold E
  generalize X / 8 = y at hy8 ⊢
  obtain ⟨U, hU⟩ : ∃ U : ℕ, U = 10 ^ 8 := ⟨_, rfl⟩
  have hU' : ((10 : ℝ) ^ 8) = U := by rw [hU]; norm_num
  have hU0 : 0 < U := by rw [hU]; norm_num
  have hU1 : (0 : ℝ) < U := by exact_mod_cast hU0
  rw [hU'] at h ⊢
  rw [← hU]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ,
    Q = 24 * U ^ 4 + 24 * U ^ 3 * y + 12 * U ^ 2 * y ^ 2 + 4 * U * y ^ 3 + y ^ 4 := ⟨_, rfl⟩
  rw [← hQ]
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have h1 := Nat.lt_mul_div_succ (24 * U ^ 5) hQ0
  generalize 24 * U ^ 5 / Q + 1 = k at h1 ⊢
  have h2 := Nat.lt_mul_div_succ (k ^ 8) (pow_pos hU0 7)
  generalize k ^ 8 / U ^ 7 + 1 = e at h2 ⊢
  have h1' : 24 * (U : ℝ) ^ 5 ≤ Q * k := by exact_mod_cast h1.le
  have h2' : (k : ℝ) ^ 8 ≤ U ^ 7 * e := by exact_mod_cast h2.le
  have hQ' : (Q : ℝ) =
      24 * U ^ 4 + 24 * U ^ 3 * y + 12 * U ^ 2 * y ^ 2 + 4 * U * y ^ 3 + y ^ 4 := by
    rw [hQ]
    push_cast
    ring
  have h3 := Real.sum_le_exp_of_nonneg (x := (y : ℝ) / U) (by positivity) 5
  have h4 : (Q : ℝ) / (24 * U ^ 4) ≤ Real.exp (y / U) := by
    refine le_trans (le_of_eq ?_) h3
    rw [hQ']
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    field_simp
    ring
  have hQ1 : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have h5 : U * Real.exp (-(y / U)) ≤ k := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (by positivity)] at h4
    have h6 : (Q : ℝ) * U ≤ Q * (k * Real.exp (y / U)) := by
      have h7 := mul_le_mul_of_nonneg_right h4 hU1.le
      have h8 := mul_le_mul_of_nonneg_right h1' (Real.exp_pos (y / U : ℝ)).le
      calc (Q : ℝ) * U ≤ Real.exp (y / U) * (24 * U ^ 4) * U := h7
        _ = 24 * U ^ 5 * Real.exp (y / U) := by ring
        _ ≤ _ := h8
        _ = _ := by ring
    exact le_of_mul_le_mul_left h6 hQ1
  have h6 := pow_le_pow_left₀ (by positivity) h5 8
  rw [mul_pow, ← Real.exp_nat_mul] at h6
  have h7 : Real.exp (-r) ≤ Real.exp ((8 : ℕ) * -(y / U : ℝ)) := by
    refine Real.exp_le_exp.2 ?_
    have : (y : ℝ) * 8 / U ≤ X / U := div_le_div_of_nonneg_right hy8 hU1.le
    push_cast
    have e1 : (8 : ℝ) * -(y / U : ℝ) = -(y * 8 / U) := by ring
    linarith
  rw [le_div_iff₀ hU1]
  have h8 : (U : ℝ) ^ 7 * (Real.exp (-r) * U) ≤ U ^ 7 * e := by
    calc (U : ℝ) ^ 7 * (Real.exp (-r) * U) = U ^ 8 * Real.exp (-r) := by ring
      _ ≤ U ^ 8 * Real.exp ((8 : ℕ) * -(y / U : ℝ)) := by gcongr
      _ ≤ _ := h6.trans h2'
  exact le_of_mul_le_mul_left h8 (by positivity)

/-- Scaled lower bound (`X / 10^8 ≤ c * ex m s`) on `[i / 25, (i + 1) / 25]` under `exp_ex_le`. -/
private def X (a b M i : ℕ) : ℕ := 4 * a * i ^ 2 * (12500000 - M * (i + 1)) / (625 * b)

private lemma exp_ex_le {a b M i : ℕ} {c m s : ℝ} (hb : 0 < b) (hc : (a : ℝ) / b ≤ c)
    (hm : m ≤ M / 10 ^ 5) (hM : M * (i + 1) ≤ 12500000) (h1 : (i : ℝ) / 25 ≤ s)
    (h2 : s ≤ (i + 1) / 25) : Real.exp (-c * ex m s) ≤ E (X a b M i) / 10 ^ 8 := by
  rw [neg_mul]
  refine exp_neg_le ?_
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hM' : (M : ℝ) * (i + 1) ≤ 12500000 := by exact_mod_cast hM
  have a1 : ((X a b M i : ℕ) : ℝ) ≤ 4 * a * i ^ 2 * (12500000 - M * (i + 1)) / (625 * b) := by
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    push_cast [Nat.cast_sub hM]
    ring
  have h0 : (0 : ℝ) ≤ i / 25 := by positivity
  have hs := h0.trans h1
  have hq : 0 ≤ 1 / 2 - (M : ℝ) / 10 ^ 5 * ((i + 1) / 25) / 10 := by
    linarith
  have hq2 : 1 / 2 - (M : ℝ) / 10 ^ 5 * ((i + 1) / 25) / 10 ≤ 1 / 2 - m * s / 10 := by
    have := mul_le_mul hm h2 hs (by positivity)
    linarith
  have h3 : ((i : ℝ) / 25) ^ 2 * (1 / 2 - (M : ℝ) / 10 ^ 5 * ((i + 1) / 25) / 10) ≤ ex m s := by
    calc _ ≤ s ^ 2 * (1 / 2 - m * s / 10) :=
          mul_le_mul (pow_le_pow_left₀ h0 h1 2) hq2 hq (sq_nonneg s)
      _ = ex m s := by unfold ex; ring
  have h4 : (a : ℝ) / b * (((i : ℝ) / 25) ^ 2 *
      (1 / 2 - (M : ℝ) / 10 ^ 5 * ((i + 1) / 25) / 10)) ≤ c * ex m s :=
    mul_le_mul hc h3 (by positivity) ((by positivity : (0 : ℝ) ≤ a / b).trans hc)
  refine le_trans (div_le_div_of_nonneg_right a1 (by positivity)) (le_trans (le_of_eq ?_) h4)
  field_simp
  ring

private lemma step (ψ : ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (fun s : ℝ ↦ ψ ⌊25 * s⌋₊) volume 0 (n / 25) ∧
      ∫ s in (0 : ℝ)..(n / 25), ψ ⌊25 * s⌋₊ = (∑ i ∈ Finset.range n, ψ i) / 25 := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / 25
  have ha (k : ℕ) : a (k + 1) = a k + 1 / 25 := by
    simp only [a]
    push_cast
    ring
  have he (k : ℕ) : EqOn (fun s : ℝ ↦ ψ ⌊25 * s⌋₊) (fun _ ↦ ψ k) (uIoo (a k) (a (k + 1))) := by
    intro s hs
    rw [ha, uIoo_of_le (by linarith)] at hs
    have h1 : (k : ℝ) / 25 < s := hs.1
    have h2 : s < (k : ℝ) / 25 + 1 / 25 := hs.2
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : ⌊25 * s⌋₊ = k := (Nat.floor_eq_iff (by linarith)).2 ⟨by linarith, by linarith⟩
    simp only [this]
  have hi (k : ℕ) : IntervalIntegrable (fun s : ℝ ↦ ψ ⌊25 * s⌋₊) volume (a k) (a (k + 1)) :=
    intervalIntegrable_const.congr_uIoo (he k).symm
  have h1 := IntervalIntegrable.trans_iterate (n := n) fun k _ ↦ hi k
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (n := n) fun k _ ↦ hi k
  have h0 : a 0 = 0 := by simp [a]
  rw [h0] at h1 h2
  refine ⟨h1, h2.symm.trans ?_⟩
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_congr_uIoo (he k), intervalIntegral.integral_const, smul_eq_mul, ha]
  ring

/-- The sum of the first terms of a sequence of natural numbers, by structural recursion. -/
private def sm (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sm f k + f k

private lemma sm_eq (f : ℕ → ℕ) (n : ℕ) : sm f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sm, ih, Finset.sum_range_succ]

/-- The integer majorant of the difference of the characteristic functions near the origin. -/
private def t1 (N M i : ℕ) : ℕ := (i + 1) ^ 2 * E (X (N - 1) N M i)

/-- The integer majorant of the difference of the characteristic functions far from the origin. -/
private def t2 (M i : ℕ) : ℕ := (E (X 1 1 M i) + E (X 1 1 0 i)) / i + 1

/-- The integer inequality that certifies the bound for `La < 10 ^ 5 * l ≤ Lb`. -/
private def check (La Lb N Nu S k : ℕ) : Bool :=
  decide (0 < S ∧ 2 ≤ N ∧ (N - 1) * Lb ^ 2 < 10 ^ 10 ∧ 10 ^ 10 ≤ N * Nu ^ 2 ∧
    (Lb + Nu) * (S + k) ≤ 12500000 ∧ 33106 * sm (t1 N (Lb + Nu)) S ≤ 661500000000000000 ∧
    33106 * sm (t1 N (Lb + Nu)) S * La * (S + k) ^ 2 +
      33106 * sm (fun j ↦ t2 (Lb + Nu) (S + j)) k * (S + k) ^ 2 * 9375000000 +
      2937468750000000000000000 * (S + k) + 398437500000000000 * E (X 1 1 0 (S + k)) ≤
    661500000000000000 * La * (S + k) ^ 2 + 39843750000000000000000000)

/-- The certificates of consecutive intervals from `La` to `79000`. -/
private def chk : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | La, [] => La == 79000
  | La, (Lb, N, Nu, S, k) :: r => check La Lb N Nu S k && chk Lb r

/-- The certificates of the twenty intervals that cover `(1 / 5, 79 / 100]`. -/
private def table : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(23750, 18, 23571, 78, 180), (27735, 14, 26727, 74, 149), (31622, 11, 30152, 70, 126),
    (35355, 9, 33334, 67, 109), (37796, 8, 35356, 64, 101), (40824, 7, 37797, 63, 90),
    (44000, 6, 40825, 61, 80), (45250, 5, 44722, 59, 74), (47750, 5, 44722, 58, 71),
    (49750, 5, 44722, 58, 68), (50250, 4, 50000, 56, 63), (51250, 4, 50000, 56, 62),
    (53250, 4, 50000, 56, 59), (57500, 4, 50000, 55, 55), (57750, 3, 57736, 53, 50),
    (58250, 3, 57736, 53, 49), (59500, 3, 57736, 53, 48), (62500, 3, 57736, 53, 46),
    (70500, 3, 57736, 52, 40), (79000, 2, 70711, 49, 30)]

private lemma chk_table : chk 20000 table = true := by decide +kernel

private lemma sm_small : sm (t1 25 40000) 275 ≤ 3209385167603 := by decide +kernel

/-! ### Laws with a large Lyapunov ratio -/

section Large

variable {μ : Measure ℝ}

private lemma one_le_thirdMoment (hμ : IsStandardizedLaw μ) : 1 ≤ thirdMoment μ := by
  have := hμ.probability
  have hb : HI μ (fun x : ℝ ↦ 2 / 3 * |x| ^ 3 + 1 / 3) (2 / 3 * thirdMoment μ + 1 / 3) :=
    ((hi_cube hμ).mul (2 / 3)).add (HI.const (1 / 3))
  have h := integral_mono (hi_sq hμ).1 hb.1 fun x ↦ by
    have h1 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    simp only [h1]
    nlinarith [mul_nonneg (sq_nonneg (|x| - 1)) (by positivity : (0 : ℝ) ≤ 2 * |x| + 1)]
  rw [hb.2, (hi_sq hμ).2] at h
  linarith

private lemma hi_normalizedSum (hμ : IsStandardizedLaw μ) (n : ℕ+) :
    MemLp (normalizedSum n) 2 (iidLaw μ) ∧ ∫ ω, normalizedSum n ω ∂iidLaw μ = 0 ∧
      ∫ ω, normalizedSum n ω ^ 2 ∂iidLaw μ = 1 := by
  have := hμ.probability
  have := iidLaw_probability hμ
  have hn : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have h2 (i : ℕ) : MemLp (fun ω : ℕ → ℝ ↦ ω i) 2 (iidLaw μ) :=
    (iidLaw_identDistrib hμ i).memLp_iff.2 (hμ.third_moment.mono_exponent (by norm_num))
  have hv (i : ℕ) : variance (fun ω : ℕ → ℝ ↦ ω i) (iidLaw μ) = 1 :=
    (iidLaw_identDistrib hμ i).variance_eq.trans hμ.variance_one
  have hm (i : ℕ) : ∫ ω : ℕ → ℝ, ω i ∂iidLaw μ = 0 :=
    (iidLaw_identDistrib hμ i).integral_eq.trans hμ.mean_zero
  have e : normalizedSum n =
      fun ω ↦ (Real.sqrt n.1)⁻¹ * (∑ i ∈ Finset.range n.1, fun ω : ℕ → ℝ ↦ ω i) ω := by
    ext ω
    rw [normalizedSum, div_eq_inv_mul, Finset.sum_apply]
  have hs : MemLp (∑ i ∈ Finset.range n.1, fun ω : ℕ → ℝ ↦ ω i) 2 (iidLaw μ) :=
    memLp_finsetSum' _ fun i _ ↦ h2 i
  have hL : MemLp (normalizedSum n) 2 (iidLaw μ) := by
    rw [e]
    exact hs.const_mul _
  have h0 : ∫ ω, normalizedSum n ω ∂iidLaw μ = 0 := by
    rw [e, integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (h2 i).integrable (by norm_num)]
    simp [hm]
  refine ⟨hL, h0, ?_⟩
  rw [← variance_of_integral_eq_zero hL.aemeasurable h0, e, variance_const_mul,
    IndepFun.variance_sum (fun i _ ↦ h2 i)
      fun i _ j _ hij ↦ (iidLaw_independent hμ).indepFun hij]
  simp only [hv, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_pow]
  rw [Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']

private lemma hi_normalizedLaw (hμ : IsStandardizedLaw μ) (n : ℕ+) :
    HI (normalizedLaw μ n) (fun s : ℝ ↦ s) 0 ∧ HI (normalizedLaw μ n) (fun s : ℝ ↦ s ^ 2) 1 := by
  have := iidLaw_probability hμ
  obtain ⟨h1, h2, h3⟩ := hi_normalizedSum hμ n
  have hm := (normalizedSum_measurable n).aemeasurable (μ := iidLaw μ)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (integrable_map_measure (by fun_prop) hm).2 (h1.integrable (by norm_num))
  · rw [normalizedLaw, integral_map hm (by fun_prop), h2]
  · exact (integrable_map_measure (by fun_prop) hm).2 h1.integrable_sq
  · rw [normalizedLaw, integral_map hm (by fun_prop), h3]

/-- Cantelli's inequality for a law of mean zero and variance one. -/
private lemma cantelli {ν : Measure ℝ} [IsProbabilityMeasure ν] (h1 : HI ν (fun s : ℝ ↦ s) 0)
    (h2 : HI ν (fun s : ℝ ↦ s ^ 2) 1) {x : ℝ} {A : Set ℝ} (hA : MeasurableSet A)
    (h : ∀ s ∈ A, x ^ 2 ≤ x * s) : ν.real A ≤ 1 / (1 + x ^ 2) := by
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hb : HI ν (fun s : ℝ ↦ ((1 + x * s) / (1 + x ^ 2)) ^ 2) (1 / (1 + x ^ 2)) := by
    refine (((HI.const (1 / (1 + x ^ 2) ^ 2)).add (h1.mul (2 * x / (1 + x ^ 2) ^ 2))).add
      (h2.mul (x ^ 2 / (1 + x ^ 2) ^ 2))).congr (fun s ↦ ?_) ?_
    · field_simp
      ring
    · field_simp
      ring
  rw [← integral_indicator_one hA, ← hb.2]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hA) hb.1 fun s ↦ ?_
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs]
    have h3 : 1 ≤ (1 + x * s) / (1 + x ^ 2) := by
      rw [le_div_iff₀ hx]
      linarith [h s hs]
    simpa using one_le_pow₀ h3 (n := 2)
  · rw [indicator_of_notMem hs]
    positivity

private lemma normalCDF_le {x : ℝ} (hx : 0 ≤ x) : normalCDF x ≤ 1 / 2 + 0.4 * x := by
  have hd (y : ℝ) : HasDerivAt normalCDF (gaussianPDFReal 0 1 y) y := hasDerivAt_stdNormal_cdf y
  have hs : 2.5 ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d4])
  have hb (y : ℝ) : deriv normalCDF y ≤ 0.4 := by
    rw [(hd y).deriv, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have h1 : Real.exp (-y ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg y])
    have h2 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 0.4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num at hs ⊢
      exact hs
    calc _ ≤ (0.4 : ℝ) * 1 := mul_le_mul h2 h1 (Real.exp_pos _).le (by norm_num)
      _ = 0.4 := mul_one _
  have h := image_sub_le_mul_sub_of_deriv_le (fun y ↦ (hd y).differentiableAt) hb hx
  have h0 : normalCDF 0 = 1 / 2 := by simp [normalCDF, cdf_gaussianReal_zero]
  rw [h0] at h
  linarith

private lemma sub_le_of_cantelli {y b p : ℝ} (hy : 0 ≤ y) (hb : b ≤ 1 / (1 + y ^ 2)) (hp : 0 ≤ p)
    (hp' : 1 / 2 - 0.4 * y ≤ p) : b - p ≤ 0.557 := by
  rcases le_total y 1 with h | h
  · have h1 : 1 / (1 + y ^ 2) ≤ 1.057 - 0.4 * y := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (y - 0.22)), sq_nonneg (y - 0.22),
        mul_nonneg hy (sq_nonneg (y - 0.22))]
    linarith
  · have h1 : 1 / (1 + y ^ 2) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith

private lemma abs_cdf_sub_le_of_variance {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1 : HI ν (fun s : ℝ ↦ s) 0) (h2 : HI ν (fun s : ℝ ↦ s ^ 2) 1) (x : ℝ) :
    |cdf ν x - normalCDF x| ≤ 0.557 := by
  have p0 : 0 ≤ normalCDF x := cdf_nonneg _ x
  have p1 : normalCDF x ≤ 1 := cdf_le_one _ x
  have h0 : normalCDF 0 = 1 / 2 := by simp [normalCDF, cdf_gaussianReal_zero]
  have hmono : Monotone normalCDF := monotone_cdf _
  have hneg : normalCDF (-x) = 1 - normalCDF x := cdf_gaussianReal_neg x
  rw [abs_le]
  rcases le_total x 0 with hx | hx
  · have c1 : cdf ν x ≤ 1 / (1 + (-x) ^ 2) := by
      rw [cdf_eq_real, neg_sq]
      refine cantelli h1 h2 measurableSet_Iic fun s hs ↦ ?_
      have : s ≤ x := hs
      nlinarith
    have c2 := normalCDF_le (neg_nonneg.2 hx)
    have c3 := sub_le_of_cantelli (neg_nonneg.2 hx) c1 p0 (by linarith)
    have c4 := hmono hx
    have c5 := cdf_nonneg ν x
    constructor <;> linarith
  · have c1 : 1 - cdf ν x ≤ 1 / (1 + x ^ 2) := by
      rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic]
      refine cantelli h1 h2 measurableSet_Iic.compl fun s hs ↦ ?_
      have : x < s := not_le.1 hs
      nlinarith
    have c2 := normalCDF_le hx
    have c3 := sub_le_of_cantelli hx c1 (sub_nonneg.2 p1) (by linarith)
    have c4 := hmono hx
    have c5 := cdf_le_one ν x
    constructor <;> linarith

end Large

/-! ### Verification on the three ranges of the Lyapunov ratio -/

section Main

variable {μ : Measure ℝ}

/-- The smoothing inequality with rational constants. -/
private lemma smoothing {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun s : ℝ ↦ s) ν) {T J : ℝ} (hT : 0 < T) {e : ℝ → ℝ}
    (he : ∀ s ∈ Ioo 0 T, ‖charFun ν s - g s‖ ≤ s * e s)
    (hei : IntervalIntegrable e volume 0 T) (hJ : ∫ s in (0 : ℝ)..T, e s ≤ J) (hJ0 : 0 ≤ J)
    (x : ℝ) : |cdf ν x - normalCDF x| ≤
      0.33106 * J + 1.25332 / T - 0.68 * (1 - g T) / T ^ 2 := by
  have h : EqOn e (fun s ↦ s * e s / s) (uIoo 0 T) := fun s hs ↦ by
    rw [uIoo_of_le hT.le] at hs
    exact (mul_div_cancel_left₀ _ hs.1.ne').symm
  have h1 := abs_cdf_sub_le hν hT (d := fun s ↦ s * e s) he (hei.congr_uIoo h) x
  rw [← intervalIntegral.integral_congr_uIoo h] at h1
  have hp := Real.pi_gt_d4
  have hp' := Real.pi_lt_d4
  have h2 : 1.04 / Real.pi * (∫ s in (0 : ℝ)..T, e s) ≤ 0.33106 * J := by
    have h3 : 1.04 / Real.pi ≤ 0.33106 := by
      rw [div_le_iff₀ Real.pi_pos]
      norm_num at hp ⊢
      linarith
    exact (mul_le_mul_of_nonneg_left hJ (by positivity)).trans (mul_le_mul_of_nonneg_right h3 hJ0)
  have h4 : Real.sqrt (Real.pi / 2) ≤ 1.25332 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    norm_num at hp' ⊢
    linarith
  have h5 := div_le_div_of_nonneg_right h4 hT.le
  linarith

private lemma g_le {i : ℕ} {s : ℝ} (h1 : (i : ℝ) / 25 ≤ s) (h2 : s ≤ (i + 1) / 25) :
    g s ≤ E (X 1 1 0 i) / 10 ^ 8 := by
  refine le_trans (le_of_eq ?_) (exp_ex_le (a := 1) (b := 1) (M := 0) (c := 1) (m := 0) one_pos
    (by norm_num) (by norm_num) (by norm_num) h1 h2)
  rw [g, ex]
  congr 1
  ring

/-- The estimate of the characteristic function near the origin on one grid interval. -/
private lemma norm_sub_le_near (hμ : IsStandardizedLaw μ) (n : ℕ+) {N M i : ℕ} {s : ℝ}
    (hN : 0 < N) (hc : ((N - 1 : ℕ) : ℝ) / N ≤ 1 - 1 / n.1)
    (hm : thirdMoment μ / Real.sqrt n.1 + 1 / Real.sqrt n.1 ≤ M / 10 ^ 5)
    (hM : M * (i + 1) ≤ 12500000) (h1 : (i : ℝ) / 25 ≤ s) (h2 : s ≤ (i + 1) / 25) :
    ‖charFun (normalizedLaw μ n) s - g s‖ ≤
      s * (thirdMoment μ / Real.sqrt n.1 * (t1 N M i / 375000000000)) := by
  have hs : 0 ≤ s := (by positivity : (0 : ℝ) ≤ i / 25).trans h1
  have hl : 0 ≤ thirdMoment μ / Real.sqrt n.1 :=
    div_nonneg (thirdMoment_nonnegative μ) (Real.sqrt_nonneg _)
  refine (norm_charFun_sub_le hμ n hs).trans ?_
  have h3 := exp_ex_le hN hc hm hM h1 h2
  have h4 := pow_le_pow_left₀ hs h2 2
  have h5 := mul_le_mul h4 h3 (Real.exp_pos _).le (by positivity)
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hs hl)
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h6
    (by norm_num : (0 : ℝ) ≤ 6)).trans (le_of_eq ?_))
  · ring
  · rw [t1]
    push_cast
    ring

/-- The estimate of the characteristic function away from the origin on one grid interval. -/
private lemma norm_sub_le_far (hμ : IsStandardizedLaw μ) (n : ℕ+) {M i : ℕ} {s : ℝ}
    (hi : 0 < i) (hm : thirdMoment μ / Real.sqrt n.1 + 1 / Real.sqrt n.1 ≤ M / 10 ^ 5)
    (hM : M * (i + 1) ≤ 12500000) (h1 : (i : ℝ) / 25 ≤ s) (h2 : s ≤ (i + 1) / 25) :
    ‖charFun (normalizedLaw μ n) s - g s‖ ≤ s * (25 * (t2 M i / 10 ^ 8)) := by
  have hs : 0 ≤ s := (by positivity : (0 : ℝ) ≤ i / 25).trans h1
  have hn : (n.1 : ℝ) ≠ 0 := by exact_mod_cast n.2.ne'
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have a1 := norm_charFun_pow_le hμ n n.1 hs
  rw [div_self hn, ← norm_pow, ← charFun_normalizedLaw hμ] at a1
  have a2 := a1.trans (exp_ex_le (a := 1) (b := 1) (c := 1) one_pos (by norm_num) hm hM h1 h2)
  have a3 := g_le h1 h2
  have a4 : ‖charFun (normalizedLaw μ n) s - g s‖ ≤ ‖charFun (normalizedLaw μ n) s‖ + g s := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (g_pos s)]
  have a5 : ((E (X 1 1 M i) + E (X 1 1 0 i) : ℕ) : ℝ) ≤ i * t2 M i := by
    rw [t2]
    exact_mod_cast (Nat.lt_mul_div_succ _ hi).le
  push_cast at a5
  have a6 : (i : ℝ) * t2 M i / 10 ^ 8 ≤ s * (25 * (t2 M i / 10 ^ 8)) := by
    have : (0 : ℝ) ≤ t2 M i / 10 ^ 8 := by positivity
    have := mul_le_mul_of_nonneg_right h1 this
    calc _ = 25 * ((i : ℝ) / 25 * (t2 M i / 10 ^ 8)) := by ring
      _ ≤ 25 * (s * (t2 M i / 10 ^ 8)) := by linarith
      _ = _ := by ring
  have a7 := div_le_div_of_nonneg_right a5 (by positivity : (0 : ℝ) ≤ 10 ^ 8)
  rw [add_div] at a7
  linarith

private lemma floor_mem {s : ℝ} (hs : 0 ≤ s) :
    (⌊25 * s⌋₊ : ℝ) / 25 ≤ s ∧ s ≤ (⌊25 * s⌋₊ + 1) / 25 := by
  have h1 := Nat.floor_le (by positivity : 0 ≤ 25 * s)
  have h2 := Nat.lt_floor_add_one (25 * s)
  constructor <;> linarith

private lemma floor_lt {s : ℝ} {k : ℕ} (hs : 0 ≤ s) (h : s < k / 25) : ⌊25 * s⌋₊ < k :=
  (Nat.floor_lt (by positivity)).2 (by linarith)

/-- Consequences of an upper bound for the Lyapunov ratio. -/
private lemma ratio_bounds (hμ : IsStandardizedLaw μ) (n : ℕ+) {Lb N Nu : ℕ} (hN : 2 ≤ N)
    (h1 : (N - 1) * Lb ^ 2 < 10 ^ 10) (h2 : 10 ^ 10 ≤ N * Nu ^ 2)
    (h : thirdMoment μ / Real.sqrt n.1 ≤ Lb / 10 ^ 5) :
    ((N - 1 : ℕ) : ℝ) / N ≤ 1 - 1 / n.1 ∧
      thirdMoment μ / Real.sqrt n.1 + 1 / Real.sqrt n.1 ≤ (Lb + Nu : ℕ) / 10 ^ 5 := by
  have hn : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have hr := Real.sqrt_pos.2 hn
  have hr2 := Real.sq_sqrt hn.le
  have h3 : 1 / Real.sqrt n.1 ≤ Lb / 10 ^ 5 :=
    (div_le_div_of_nonneg_right (one_le_thirdMoment hμ) hr.le).trans h
  have h4 : (1 / Real.sqrt n.1) ^ 2 = 1 / n.1 := by rw [div_pow, one_pow, hr2]
  have h5 : N ≤ n.1 := by
    by_contra hc
    have h6 : (n.1 : ℝ) ≤ (N - 1 : ℕ) := by exact_mod_cast Nat.le_sub_one_of_lt (not_le.1 hc)
    have h7 := pow_le_pow_left₀ (by positivity) h3 2
    rw [h4, div_le_iff₀ hn] at h7
    have h8 : ((N - 1 : ℕ) : ℝ) * Lb ^ 2 < 10 ^ 10 := by exact_mod_cast h1
    have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ (Lb / 10 ^ 5) ^ 2)
    have e : ((Lb : ℝ) / 10 ^ 5) ^ 2 * (N - 1 : ℕ) = (N - 1 : ℕ) * Lb ^ 2 / 10 ^ 10 := by ring
    rw [e] at h9
    have h10 : ((N - 1 : ℕ) : ℝ) * Lb ^ 2 / 10 ^ 10 < 1 := by
      rw [div_lt_one (by positivity)]
      exact h8
    linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by lia : 0 < N)
  have h5' : (N : ℝ) ≤ n.1 := by exact_mod_cast h5
  have h11 : 1 / (n.1 : ℝ) ≤ 1 / N := one_div_le_one_div_of_le hN0 h5'
  constructor
  · rw [Nat.cast_sub (by lia), sub_div, div_self hN0.ne', Nat.cast_one]
    linarith
  · have h12 : 1 / Real.sqrt n.1 ≤ Nu / 10 ^ 5 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [h4]
      refine h11.trans ?_
      rw [div_le_iff₀ hN0]
      have h13 : (10 : ℝ) ^ 10 ≤ N * Nu ^ 2 := by exact_mod_cast h2
      have e : ((Nu : ℝ) / 10 ^ 5) ^ 2 * N = N * Nu ^ 2 / 10 ^ 10 := by ring
      rw [e, le_div_iff₀ (by positivity), one_mul]
      exact h13
    push_cast
    rw [add_div]
    linarith

/-- The bound when the Lyapunov ratio is at most `1 / 5`. -/
private lemma bound_small (hμ : IsStandardizedLaw μ) (n : ℕ+)
    (hl : thirdMoment μ / Real.sqrt n.1 ≤ 1 / 5) (x : ℝ) :
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      7056 / 10000 * (thirdMoment μ / Real.sqrt n.1) := by
  have := normalizedLaw_probability hμ n
  have hn : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have hr := Real.sqrt_pos.2 hn
  have hl0 : 0 < thirdMoment μ / Real.sqrt n.1 := div_pos (thirdMoment_positive hμ) hr
  have hnu : 1 / Real.sqrt n.1 ≤ thirdMoment μ / Real.sqrt n.1 :=
    div_le_div_of_nonneg_right (one_le_thirdMoment hμ) hr.le
  obtain ⟨hc, hm⟩ := ratio_bounds hμ n (Lb := 20000) (N := 25) (Nu := 20000) (by norm_num)
    (by norm_num) (by norm_num) (hl.trans (by norm_num))
  have hnear (i : ℕ) (hi : i < 275) (s : ℝ) := norm_sub_le_near hμ n (N := 25) (M := 40000)
    (i := i) (s := s) (by norm_num) hc (hm.trans (by norm_num)) (by lia)
  have hfar (s : ℝ) (hs : 0 ≤ s) := norm_charFun_sub_le hμ n hs
  set l := thirdMoment μ / Real.sqrt n.1 with hldef
  set nu := 1 / Real.sqrt n.1 with hnudef
  have hc' : (0.96 : ℝ) ≤ 1 - 1 / n.1 := le_trans (by norm_num) hc
  set T := 2.2 / l with hTdef
  have hT11 : 11 ≤ T := by
    rw [hTdef, le_div_iff₀ hl0]
    linarith
  have hT : 0 < T := by linarith
  have hlT : l * T = 2.2 := by
    rw [hTdef]
    field_simp
  let w1 : ℝ → ℝ := fun s ↦ (fun i : ℕ ↦ (t1 25 40000 i / 375000000000 : ℝ)) ⌊25 * s⌋₊
  let w2 : ℝ → ℝ := fun s ↦ s ^ 3 * Real.exp (-(0.0576 * s ^ 2)) / 66
  let w : ℝ → ℝ := fun s ↦ if s < 11 then w1 s else w2 s
  obtain ⟨i1, v1⟩ := step (fun i : ℕ ↦ (t1 25 40000 i / 375000000000 : ℝ)) 275
  have e11 : ((275 : ℕ) : ℝ) / 25 = 11 := by norm_num
  rw [e11] at i1 v1
  have q1 : EqOn w1 w (uIoo 0 11) := fun s hs ↦ by
    rw [uIoo_of_le (by norm_num)] at hs
    simp only [w, ite_eq_left hs.2]
  have q2 : EqOn w2 w (uIoo 11 T) := fun s hs ↦ by
    rw [uIoo_of_le hT11] at hs
    simp only [w, ite_eq_right (not_lt.2 hs.1.le)]
  have i2 : IntervalIntegrable w2 volume 11 T := Continuous.intervalIntegrable (by fun_prop) _ _
  have j1 : IntervalIntegrable w volume 0 11 := IntervalIntegrable.congr_uIoo i1 q1
  have j2 : IntervalIntegrable w volume 11 T := i2.congr_uIoo q2
  have hv1 : ∫ s in (0 : ℝ)..11, w1 s ≤ 0.3424 := by
    refine v1.trans_le ?_
    rw [← Finset.sum_div, ← Nat.cast_sum, ← sm_eq]
    have h : ((sm (t1 25 40000) 275 : ℕ) : ℝ) ≤ 3209385167603 := by exact_mod_cast sm_small
    rw [div_div, div_le_iff₀ (by norm_num)]
    exact h.trans (by norm_num)
  have hv2 : ∫ s in (11 : ℝ)..T, w2 s ≤ 0.018 := by
    have hd (s : ℝ) : HasDerivAt (fun s ↦ -((s ^ 2 / 0.1152 + 1 / (2 * 0.0576 ^ 2)) *
        Real.exp (-(0.0576 * s ^ 2))) / 66) (w2 s) s := by
      refine (((((((hasDerivAt_id s).pow 2).div_const 0.1152).add_const
        (1 / (2 * 0.0576 ^ 2 : ℝ))).mul
        ((((hasDerivAt_id s).pow 2).const_mul 0.0576).neg.exp)).neg).div_const 66).congr_deriv ?_
      simp only [w2, id, Pi.pow_apply]
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) i2]
    have h1 : Real.exp (-(0.0576 * 11 ^ 2)) ≤ E 696000000 / 10 ^ 8 :=
      exp_neg_le (by norm_num)
    have h2 : E 696000000 ≤ 96600 := by decide +kernel
    have h3 : (E 696000000 : ℝ) ≤ 96600 := by exact_mod_cast h2
    have h4 : 0 ≤ (T ^ 2 / 0.1152 + 1 / (2 * 0.0576 ^ 2)) * Real.exp (-(0.0576 * T ^ 2)) := by
      positivity
    have h5 : Real.exp (-(0.0576 * 11 ^ 2)) ≤ 0.000966 := h1.trans (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5
      (by norm_num : (0 : ℝ) ≤ 11 ^ 2 / 0.1152 + 1 / (2 * 0.0576 ^ 2))
    have h7 : (11 ^ 2 / 0.1152 + 1 / (2 * 0.0576 ^ 2) : ℝ) * 0.000966 / 66 ≤ 0.018 := by norm_num
    linarith
  have hw : ∫ s in (0 : ℝ)..T, w s ≤ 0.3604 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2,
      ← intervalIntegral.integral_congr_uIoo q1, ← intervalIntegral.integral_congr_uIoo q2]
    linarith
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 T) :
      ‖charFun (normalizedLaw μ n) s - g s‖ ≤ s * (l * w s) := by
    rcases lt_or_ge s 11 with h | h
    · obtain ⟨f1, f2⟩ := floor_mem hs.1.le
      have h1 := hnear _ (floor_lt hs.1.le (by linarith)) s f1 f2
      simpa only [w, ite_eq_left h] using h1
    · refine (hfar s hs.1.le).trans ?_
      have h1 : (l + nu) * s ≤ 4.4 := by
        have h2 : l * s ≤ 2.2 := by
          rw [← hlT]
          exact mul_le_mul_of_nonneg_left hs.2.le hl0.le
        have h3 := mul_le_mul_of_nonneg_right hnu hs.1.le
        linarith
      have h2 : 0.06 * s ^ 2 ≤ ex (l + nu) s := by
        have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
        unfold ex
        linarith
      have h3 : 0.0576 * s ^ 2 ≤ (1 - 1 / n.1) * ex (l + nu) s := by
        have h4 := mul_le_mul hc' h2 (by positivity) (le_trans (by norm_num) hc')
        linarith
      have h4 : Real.exp (-(1 - 1 / n.1 : ℝ) * ex (l + nu) s) ≤
          Real.exp (-(0.0576 * s ^ 2)) := Real.exp_le_exp.2 (by linarith)
      have h5 : l * s ^ 3 / 6 ≤ s * l * s ^ 3 / 66 := by
        have h6 : 0 ≤ l * s ^ 3 := mul_nonneg hl0.le (pow_nonneg hs.1.le 3)
        have h7 := mul_le_mul_of_nonneg_right h h6
        linarith
      have h8 := mul_le_mul h5 h4 (Real.exp_pos _).le
        (div_nonneg (mul_nonneg (mul_nonneg hs.1.le hl0.le) (pow_nonneg hs.1.le 3)) (by norm_num))
      refine h8.trans (le_of_eq ?_)
      simp only [w, w2, ite_eq_right (not_lt.2 h)]
      ring
  have hfin := smoothing (hi_normalizedLaw hμ n).1.1 hT (J := l * 0.3604) hbound
    ((j1.trans j2).const_mul l) (by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hw hl0.le) (by positivity) x
  have g1 : g T ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg T])
  have h1 : 0 ≤ 0.68 * (1 - g T) / T ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 g1)) (sq_nonneg T)
  have h2 : 1.25332 / T = 1.25332 / 2.2 * l := by
    rw [hTdef]
    field_simp
  rw [h2] at hfin
  linarith

/-- The bound on an interval of Lyapunov ratios with a valid integer certificate. -/
private lemma bound_of_check {La Lb N Nu S k : ℕ} (h : check La Lb N Nu S k = true)
    (hμ : IsStandardizedLaw μ) (n : ℕ+) (h1 : (La : ℝ) / 10 ^ 5 ≤ thirdMoment μ / Real.sqrt n.1)
    (h2 : thirdMoment μ / Real.sqrt n.1 ≤ Lb / 10 ^ 5) (x : ℝ) :
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      7056 / 10000 * (thirdMoment μ / Real.sqrt n.1) := by
  have := normalizedLaw_probability hμ n
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := of_decide_eq_true h
  obtain ⟨hc, hm⟩ := ratio_bounds hμ n c2 c3 c4 h2
  have hl0 : 0 ≤ thirdMoment μ / Real.sqrt n.1 :=
    div_nonneg (thirdMoment_nonnegative μ) (Real.sqrt_nonneg _)
  generalize Lb + Nu = M at hm c5 c6 c7
  have hMi (i : ℕ) (hi : i < S + k) : M * (i + 1) ≤ 12500000 :=
    (Nat.mul_le_mul_left M hi).trans c5
  have hnear (i : ℕ) (hi : i < S) (s : ℝ) := norm_sub_le_near hμ n (N := N) (M := M)
    (i := i) (s := s) (by lia) hc hm (hMi i (by lia))
  have hfar (i : ℕ) (hi : S ≤ i) (hi' : i < S + k) (s : ℝ) := norm_sub_le_far hμ n (M := M)
    (i := i) (s := s) (by lia) hm (hMi i hi')
  set l := thirdMoment μ / Real.sqrt n.1 with hldef
  let ψ : ℕ → ℝ := fun i ↦ if i < S then l * (t1 N M i / 375000000000) else
    25 * (t2 M i / 10 ^ 8)
  obtain ⟨i1, v1⟩ := step ψ (S + k)
  have hT0 : (0 : ℝ) < (S + k : ℕ) := by exact_mod_cast (by lia : 0 < S + k)
  have hT : (0 : ℝ) < (S + k : ℕ) / 25 := by positivity
  have hbound (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) ((S + k : ℕ) / 25)) :
      ‖charFun (normalizedLaw μ n) s - g s‖ ≤ s * ψ ⌊25 * s⌋₊ := by
    obtain ⟨f1, f2⟩ := floor_mem hs.1.le
    have f3 := floor_lt hs.1.le hs.2
    rcases lt_or_ge ⌊25 * s⌋₊ S with h3 | h3
    · simpa only [ψ, ite_eq_left h3] using hnear _ h3 s f1 f2
    · simpa only [ψ, ite_eq_right (not_lt.2 h3)] using hfar _ h3 f3 s f1 f2
  have hsum : (∑ i ∈ Finset.range (S + k), ψ i) / 25 =
      l * (sm (t1 N M) S / 9375000000000) + sm (fun j ↦ t2 M (S + j)) k / 10 ^ 8 := by
    have s1 : ∑ i ∈ Finset.range S, ψ i = l * (sm (t1 N M) S / 375000000000) := by
      rw [sm_eq, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [ψ, ite_eq_left (Finset.mem_range.1 hi)]
    have s2 : ∑ j ∈ Finset.range k, ψ (S + j) =
        25 * (sm (fun j ↦ t2 M (S + j)) k / 10 ^ 8) := by
      rw [sm_eq, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ψ, ite_eq_right (not_lt.2 (Nat.le_add_right S j))]
    rw [Finset.sum_range_add, s1, s2]
    ring
  rw [hsum] at v1
  have hfin := smoothing (hi_normalizedLaw hμ n).1.1 hT hbound i1 v1.le (by positivity) x
  have hG := g_le (i := S + k) (s := (S + k : ℕ) / 25) le_rfl (by linarith)
  have d6 : 33106 * (sm (t1 N M) S : ℝ) ≤ 661500000000000000 := by exact_mod_cast c6
  have d7 : 33106 * (sm (t1 N M) S : ℝ) * La * (S + k : ℕ) ^ 2 +
      33106 * (sm (fun j ↦ t2 M (S + j)) k : ℝ) * (S + k : ℕ) ^ 2 * 9375000000 +
      2937468750000000000000000 * (S + k : ℕ) + 398437500000000000 * (E (X 1 1 0 (S + k)) : ℝ) ≤
      661500000000000000 * La * (S + k : ℕ) ^ 2 + 39843750000000000000000000 := by
    exact_mod_cast c7
  generalize (sm (t1 N M) S : ℝ) = a at *
  generalize (sm (fun j ↦ t2 M (S + j)) k : ℝ) = b at *
  generalize (E (X 1 1 0 (S + k)) : ℝ) = G at *
  generalize ((S + k : ℕ) : ℝ) = t at *
  generalize g (t / 25) = G' at *
  have h3 : 0.68 * (1 - G / 10 ^ 8) / (t / 25) ^ 2 ≤ 0.68 * (1 - G') / (t / 25) ^ 2 := by
    gcongr
  have h4 : (7056 / 10000 - 0.33106 * (a / 9375000000000)) * (La / 10 ^ 5) ≤
      (7056 / 10000 - 0.33106 * (a / 9375000000000)) * l :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h5 : 0 ≤ (7056 / 10000 - 0.33106 * (a / 9375000000000)) * (La / 10 ^ 5) -
      (0.33106 * (b / 10 ^ 8) + 1.25332 / (t / 25) -
        0.68 * (1 - G / 10 ^ 8) / (t / 25) ^ 2) := by
    have e : (7056 / 10000 - 0.33106 * (a / 9375000000000)) * ((La : ℝ) / 10 ^ 5) -
        (0.33106 * (b / 10 ^ 8) + 1.25332 / (t / 25) -
          0.68 * (1 - G / 10 ^ 8) / (t / 25) ^ 2) =
        (661500000000000000 * La * t ^ 2 + 39843750000000000000000000 -
          (33106 * a * La * t ^ 2 + 33106 * b * t ^ 2 * 9375000000 +
            2937468750000000000000000 * t + 398437500000000000 * G)) /
          (93750000000000000000000 * t ^ 2) := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (sub_nonneg.2 d7) (by positivity)
  linarith

/-- The bound above the left end point of a chain of valid certificates that reaches `0.79`. -/
private lemma bound_of_chk (hμ : IsStandardizedLaw μ) (n : ℕ+) (x : ℝ)
    (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (La : ℕ)
    (h : chk La L = true) (h1 : (La : ℝ) / 10 ^ 5 ≤ thirdMoment μ / Real.sqrt n.1) :
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      7056 / 10000 * (thirdMoment μ / Real.sqrt n.1) := by
  induction L generalizing La with
  | nil =>
    have h2 : La = 79000 := by simpa only [chk, beq_iff_eq] using h
    have := normalizedLaw_probability hμ n
    obtain ⟨h3, h4⟩ := hi_normalizedLaw hμ n
    have h5 := abs_cdf_sub_le_of_variance h3 h4 x
    rw [h2] at h1
    norm_num at h1 h5 ⊢
    linarith
  | cons c r ih =>
    obtain ⟨Lb, N, Nu, S, k⟩ := c
    rw [chk, Bool.and_eq_true] at h
    rcases le_total (thirdMoment μ / Real.sqrt n.1) (Lb / 10 ^ 5) with h3 | h3
    · exact bound_of_check h.1 hμ n h1 h3 x
    · exact ih Lb h.2 h3

end Main

/-- **Statement of Shevtsova's 2006 Berry–Esseen bound.** Let $C_0$ be the infimum of all
real $C$ such that for every real probability law $\mu$ with mean $0$, variance $1$ and finite
third absolute moment $\rho = \int |x|^3\,d\mu$, and every integer $n \ge 1$, the distribution
function $F_n$ of $(X_1 + \dots + X_n)/\sqrt{n}$, for independent $X_1, \dots, X_n$ with law
$\mu$, satisfies $\sup_x |F_n(x) - \Phi(x)| \le C \rho / \sqrt{n}$, where $\Phi$ is the
standard normal distribution function. This is the proposition $C_0 \le 0.7056$.

Source: catalogue C19a, upper row She2006; retained Shevtsova2011 introduction reports it. -/
def shevtsova2006UpperBound : Prop := value ≤ (7056 / 10000 : ℝ)

/-- **Shevtsova's 2006 Berry–Esseen bound.** Let $C_0$ be the infimum of all
real $C$ such that for every real probability law $\mu$ with mean $0$, variance $1$ and finite
third absolute moment $\rho = \int |x|^3\,d\mu$, and every integer $n \ge 1$, the distribution
function $F_n$ of $(X_1 + \dots + X_n)/\sqrt{n}$, for independent $X_1, \dots, X_n$ with law
$\mu$, satisfies $\sup_x |F_n(x) - \Phi(x)| \le C \rho / \sqrt{n}$, where $\Phi$ is the
standard normal distribution function. Then $C_0 \le 0.7056$.

Source: catalogue C19a, She2006 upper row. -/
public theorem shevtsova2006UpperBound_holds : shevtsova2006UpperBound := by
  refine value_le_of_isAdmissible fun μ hμ n ↦ (error_le_iff μ n _).2 fun x ↦ ?_
  rw [mul_div_assoc]
  rcases le_total (thirdMoment μ / Real.sqrt n.1) (1 / 5) with h | h
  · exact bound_small hμ n h x
  · exact bound_of_chk hμ n x table 20000 chk_table (le_trans (by norm_num) h)

end BerryEsseenWanted
