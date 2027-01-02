/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.Basic
public import MathlibExt.NumberTheory.SelbergClassFunction
public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsHasSumLogDerivZero

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.Analysis.Complex.PeriodicEntire
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Exclusion of far-left a-points for Selberg class derivatives

`MetaMathlibExt.SelbergClassFunction.exists_no_aPoint_left` excludes a-points of a
positive-order derivative sufficiently far to the left and at sufficiently large absolute height.
It assumes that the target value is nonzero or some Dirichlet coefficient beyond the first
is nonzero. With Gamma factors, the proof combines a uniform digamma bound with Cauchy's
estimate for derivatives. Without Gamma factors, it uses the conductor and the reflected
Dirichlet series.

## References

* M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui,
  *On the a-Points of the kth Derivative of an L-Function in the Selberg Class*,
  INTEGERS 24 (2024), Article A11, Lemma 3.
-/

open Complex ComplexConjugate Filter Set
open scoped Topology

namespace MetaMathlibExt.SelbergClassFunction

private lemma analyticAt_value (F : SelbergClassFunction) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ F.toFun s := by
  obtain ⟨m, g, hg, -, heq⟩ := F.analyticContinuation
  have h : AnalyticAt ℂ (fun z ↦ g z / (z - 1) ^ m) s :=
    (hg.analyticAt s).div ((analyticAt_id.sub analyticAt_const).pow m)
      (pow_ne_zero _ (sub_ne_zero.mpr hs))
  apply h.congr
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz
  rw [heq z hz, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hz))]

private lemma value_near_one (F : SelbergClassFunction) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ z : ℂ, R ≤ z.re → ‖F.toFun z - 1‖ ≤ ε := by
  let b (n : ℕ) := ‖LSeries.term F.coeff 2 (n + 2)‖
  have hb : Summable b :=
    (summable_nat_add_iff 2).mpr ((F.lseries 2 (by norm_num)).1.norm)
  let B : ℝ := ∑' n, b n
  have hlim : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ (2 - x) * B) atTop (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ 2 - x) atTop atBot :=
      tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨2 - b, fun x hx ↦ by linarith⟩
    have h := (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num : (1 : ℝ) < 2)).comp hsub
    simpa only [zero_mul, Function.comp_def] using h.mul_const B
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hε))
  refine ⟨max R 2, le_max_right .., fun z hz ↦ ?_⟩
  have hz2 : 2 ≤ z.re := (le_max_right R 2).trans hz
  obtain ⟨hs, heq⟩ := F.lseries z (by linarith)
  let t (n : ℕ) := LSeries.term F.coeff z (n + 2)
  have ht : Summable t := (summable_nat_add_iff 2).mpr hs
  have hsplit : 1 + ∑' n, t n = F.toFun z := by
    rw [← heq]
    simpa [t, LSeries, Finset.sum_range_succ, LSeries.term_of_ne_zero one_ne_zero,
      F.coeff_one] using hs.sum_add_tsum_nat_add 2
  have hpoint (n : ℕ) : ‖t n‖ ≤ (2 : ℝ) ^ (2 - z.re) * b n := by
    have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
    have hp : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    simp only [t, b, LSeries.norm_term_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, Complex.re_ofNat]
    calc
      _ = ((n + 2 : ℕ) : ℝ) ^ (2 - z.re) *
          (‖F.coeff (n + 2)‖ / ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ)) := by
        rw [Real.rpow_sub hp]
        field_simp [Real.rpow_ne_zero _ hp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hn (by linarith))
        (by positivity)
  rw [← hsplit, add_sub_cancel_left]
  calc
    ‖∑' n, t n‖ ≤ ∑' n, ‖t n‖ := norm_tsum_le_tsum_norm ht.norm
    _ ≤ (2 : ℝ) ^ (2 - z.re) * B := by
      rw [← tsum_mul_left]
      exact ht.norm.tsum_le_tsum hpoint (hb.mul_left _)
    _ ≤ ε := (hR z.re ((le_max_left R 2).trans hz)).le

private noncomputable def reflected (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  conj (f (1 - conj z))

private lemma reflected_iteratedDeriv (f : ℂ → ℂ) (k : ℕ) (s : ℂ) :
    iteratedDeriv k (reflected f) s = (-1 : ℂ) ^ k * reflected (iteratedDeriv k f) s := by
  have hc (g : ℂ → ℂ) (n : ℕ) :
      iteratedDeriv n (conj ∘ g ∘ conj) = conj ∘ iteratedDeriv n g ∘ conj := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ, ih, deriv_conj_conj, iteratedDeriv_succ]
  change iteratedDeriv k (conj ∘ (fun w ↦ f (1 - w)) ∘ conj) s = _
  rw [hc, iteratedDeriv_comp_const_sub]
  simp [reflected, smul_eq_mul]

private lemma reflected_analyticAt (F : SelbergClassFunction) {s : ℂ} (hs : s.re < 0) :
    AnalyticAt ℂ (reflected F.toFun) s := by
  refine DifferentiableOn.analyticAt (s := {z : ℂ | z.re < 0}) ?_
    ((isOpen_lt continuous_re continuous_const).mem_nhds hs)
  intro z hz
  change z.re < 0 at hz
  apply DifferentiableAt.differentiableWithinAt
  have hn : 1 - conj z ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    apply (ne_of_lt hz)
    simpa using this
  have h := (analyticAt_value F hn).differentiableAt.comp (conj z)
    ((differentiableAt_const (c := (1 : ℂ))).sub differentiableAt_id)
  change DifferentiableAt ℂ (fun x ↦ conj (F.toFun (1 - conj x))) z
  simpa only [conj_conj, Function.comp_def] using h.conj_conj

private lemma reflected_value_near_one (F : SelbergClassFunction) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : ℝ, E ≤ -1 ∧ ∀ z : ℂ, z.re ≤ E → ‖reflected F.toFun z - 1‖ ≤ ε := by
  obtain ⟨R, hR, h⟩ := value_near_one F hε
  refine ⟨1 - R, by linarith, fun z hz ↦ ?_⟩
  have h' := h (1 - conj z) (by simp; linarith)
  change ‖conj (F.toFun (1 - conj z)) - 1‖ ≤ ε
  calc
    _ = ‖conj (F.toFun (1 - conj z) - 1)‖ := by simp
    _ ≤ ε := by simpa only [Complex.norm_conj] using h'

private lemma logDeriv_reflected_small (F : SelbergClassFunction) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : ℝ, E ≤ -2 ∧ ∀ s : ℂ, s.re ≤ E →
      reflected F.toFun s ≠ 0 ∧ ‖logDeriv (reflected F.toFun) s‖ ≤ ε := by
  let δ := min (1 / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨E, hE, hval⟩ := reflected_value_near_one F hδ
  refine ⟨E - 1, by linarith, fun s hs ↦ ?_⟩
  have hcenter := hval s (by linarith)
  have hlower : 1 / 2 ≤ ‖reflected F.toFun s‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (reflected F.toFun s)
    rw [norm_sub_rev, norm_one] at h
    have hδ' : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hne := norm_pos_iff.mp (by linarith : 0 < ‖reflected F.toFun s‖)
  refine ⟨hne, ?_⟩
  have hball (z : ℂ) (hz : z ∈ Metric.closedBall s 1) : z.re ≤ E := by
    have hnorm : ‖z - s‖ ≤ 1 := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have h := (Complex.re_le_norm (z - s)).trans hnorm
    simp only [sub_re] at h
    linarith
  have ha : AnalyticOnNhd ℂ (fun z ↦ reflected F.toFun z - 1) (closure (Metric.ball s 1)) :=
    fun z hz ↦ (reflected_analyticAt F
      (by linarith [hball z (Metric.closure_ball_subset_closedBall hz)])).sub analyticAt_const
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1
    (by norm_num : (0 : ℝ) < 1) ha.differentiableOn.diffContOnCl
    (fun z hz ↦ hval z (hball z (Metric.sphere_subset_closedBall hz)))
  have hd' : ‖deriv (reflected F.toFun) s‖ ≤ δ := by
    simpa [iteratedDeriv_one, deriv_sub_const] using hd
  rw [logDeriv_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
  exact hd'.trans ((min_le_right _ _).trans (by nlinarith))

private lemma norm_le_norm_add_of_re {z : ℂ} (hz : 0 ≤ z.re) (x : ℝ) (hx : 0 ≤ x) :
    ‖z‖ ≤ ‖z + (x : ℂ)‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero]
  nlinarith [mul_nonneg hz hx, sq_nonneg x]

private lemma digamma_right_bound {z : ℂ} (hz : 1 < z.re) :
    ‖digamma z - (Real.log ‖z‖ : ℂ)‖ ≤ 14 := by
  let N := ⌊‖z‖⌋₊
  let y : ℝ := N + 1
  have hnorm : 1 < ‖z‖ := hz.trans_le (re_le_norm z)
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hnorm.le)
  have hy : 2 ≤ y := by
    dsimp [y]
    exact_mod_cast Nat.succ_le_succ hN
  have hzy : ‖z‖ ≤ y := (Nat.lt_floor_add_one _).le
  have hyz : y ≤ 2 * ‖z‖ := by
    have h := Nat.floor_le (norm_nonneg z)
    dsimp [y, N]
    linarith
  have hs := (hasSum_digamma_series z hz).sub
    (hasSum_digamma_series (y : ℂ) (by simp; linarith))
  have hdiff (n : ℕ) :
      digammaSeriesTerm n z - digammaSeriesTerm n (y : ℂ) =
        (z - (y : ℂ)) / (((n : ℂ) + z) * ((n : ℂ) + (y : ℂ))) := by
    have hnz : (n : ℂ) + z ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hny : (n : ℂ) + (y : ℂ) ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith [Nat.cast_nonneg (α := ℝ) n]
    unfold digammaSeriesTerm
    field_simp
    ring
  let majorant (n : ℕ) := 6 * y * (1 / (y + n - 1) - 1 / (y + n))
  have hmajor (n : ℕ) :
      ‖digammaSeriesTerm n z - digammaSeriesTerm n (y : ℂ)‖ ≤ majorant n := by
    have hz' : ‖z‖ ≤ ‖(n : ℂ) + z‖ := by
      rw [add_comm]
      simpa using norm_le_norm_add_of_re (by linarith : 0 ≤ z.re) (n : ℝ) (Nat.cast_nonneg n)
    have hn' : (n : ℝ) ≤ ‖(n : ℂ) + z‖ := by
      have h := Complex.re_le_norm ((n : ℂ) + z)
      simp only [add_re, natCast_re] at h
      linarith
    have hb : y + (n : ℝ) ≤ 3 * ‖(n : ℂ) + z‖ := by linarith
    have hp : 0 < y + (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnz : 0 < ‖(n : ℂ) + z‖ := zero_lt_one.trans (hnorm.trans_le hz')
    have hny : ‖(n : ℂ) + (y : ℂ)‖ = y + (n : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_of_nonneg (by linarith)]
      ring
    have htop : ‖z - (y : ℂ)‖ ≤ 2 * y := by
      have h := norm_sub_le z (y : ℂ)
      rw [Complex.norm_of_nonneg (by linarith : 0 ≤ y)] at h
      linarith
    rw [hdiff, norm_div, norm_mul, hny]
    have heq : majorant n = (6 * y) / ((y + n - 1) * (y + n)) := by
      dsimp [majorant]
      field_simp
      ring
    rw [heq, div_le_div_iff₀ (mul_pos hnz (by linarith)) (mul_pos hp (by linarith))]
    have hden : (y + (n : ℝ) - 1) * (y + (n : ℝ)) ≤
        3 * (‖(n : ℂ) + z‖ * (y + (n : ℝ))) := by
      nlinarith [mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ y + (n : ℝ))]
    nlinarith [mul_le_mul htop hden (by positivity : 0 ≤ (y + (n : ℝ) - 1) * (y + (n : ℝ)))
      (by linarith : 0 ≤ 2 * y)]
  have hsum (m : ℕ) : ∑ n ∈ Finset.range m, majorant n =
      6 * y * (1 / (y - 1) - 1 / (y + m - 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [majorant, Nat.cast_succ]
      ring_nf
  have hfinite (m : ℕ) :
      ‖∑ n ∈ Finset.range m, (digammaSeriesTerm n z - digammaSeriesTerm n (y : ℂ))‖ ≤ 12 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hmajor n).trans ?_)
    rw [hsum]
    have hm : 0 ≤ 1 / (y + (m : ℝ) - 1) := by
      exact one_div_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hb : (6 * y) * (1 / (y - 1)) ≤ 12 := by
      rw [mul_one_div, div_le_iff₀ (by linarith : 0 < y - 1)]
      linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 6 * y) hm]
  have hψ : ‖digamma z - digamma (y : ℂ)‖ ≤ 12 := by
    have ht := hs.tendsto_sum_nat.norm
    simp only [add_sub_add_right_eq_sub] at ht
    exact le_of_tendsto ht (Eventually.of_forall hfinite)
  have hlow := log_le_harmonic_floor ‖z‖ (norm_nonneg z)
  have hhigh := harmonic_floor_le_one_add_log ‖z‖ hnorm.le
  have hreal : |(harmonic N : ℝ) - Real.eulerMascheroniConstant - Real.log ‖z‖| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> dsimp [N] <;>
      linarith [Real.one_half_lt_eulerMascheroniConstant,
        Real.eulerMascheroniConstant_lt_two_thirds]
  have hreal' : ‖digamma (y : ℂ) - (Real.log ‖z‖ : ℂ)‖ ≤ 2 := by
    have hy' : (y : ℂ) = (N : ℂ) + 1 := by simp [y]
    rw [hy', digamma_nat_add_one]
    exact_mod_cast hreal
  calc
    _ = ‖(digamma z - digamma (y : ℂ)) + (digamma (y : ℂ) - (Real.log ‖z‖ : ℂ))‖ := by
      congr 1
      ring
    _ ≤ 14 := (norm_add_le _ _).trans (by linarith)

-- Compare logarithms using upper and lower bounds for the ratio of two norms.
private lemma abs_log_sub_log_le {u v C : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h₁ : u ≤ C * v) (h₂ : v ≤ C * u) (hC : 0 < C) :
    |Real.log u - Real.log v| ≤ Real.log C := by
  have h₁' := Real.log_le_log hu h₁
  have h₂' := Real.log_le_log hv h₂
  rw [Real.log_mul hC.ne' hv.ne'] at h₁'
  rw [Real.log_mul hC.ne' hu.ne'] at h₂'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma not_pole {z : ℂ} (h : z.im ≠ 0) (n : ℕ) : z ≠ -(n : ℂ) := by
  intro he
  apply h
  simpa using congrArg Complex.im he

private lemma norm_cos_pi_le (z : ℂ) : ‖cos (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
  rw [Complex.cos, norm_div]
  norm_num only [Complex.norm_ofNat]
  have he : ((Real.pi : ℂ) * z * I).re = -Real.pi * z.im := by simp [mul_im, neg_mul]
  have hn : (-((Real.pi : ℂ) * z) * I).re = Real.pi * z.im := by simp [mul_im]
  have h₁ : -Real.pi * z.im ≤ Real.pi * |z.im| := by
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self z.im) Real.pi_pos.le
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp, he, hn]
  linarith [Real.exp_le_exp.mpr h₁, Real.exp_le_exp.mpr h₂]

private lemma digamma_bound : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| →
    ‖digamma z - (Real.log ‖z‖ : ℂ)‖ ≤ C := by
  refine ⟨16 + Real.log 3 + 4 * Real.pi, fun z hz ↦ ?_⟩
  have him : z.im ≠ 0 := by intro he; rw [he, abs_zero] at hz; linarith
  have hnorm : 1 ≤ ‖z‖ := hz.trans (abs_im_le_norm z)
  have hlog_bound (w : ℂ) (hw : 1 ≤ ‖w‖) (h₁ : ‖w‖ ≤ ‖z‖ + 2) (h₂ : ‖z‖ ≤ ‖w‖ + 2) :
      ‖(Real.log ‖w‖ : ℂ) - (Real.log ‖z‖ : ℂ)‖ ≤ Real.log 3 := by
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact abs_log_sub_log_le (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
  by_cases hr : 0 ≤ z.re
  · have hright := digamma_right_bound (z := z + 2) (by simp; linarith)
    have hlog : ‖(Real.log ‖z + 2‖ : ℂ) - (Real.log ‖z‖ : ℂ)‖ ≤ Real.log 3 := by
      have hmono : ‖z‖ ≤ ‖z + 2‖ := by simpa using norm_le_norm_add_of_re hr 2 (by norm_num)
      apply hlog_bound _ (hnorm.trans hmono)
      · simpa using norm_add_le z (2 : ℂ)
      · linarith
    have hnorm' : 1 ≤ ‖z + 1‖ := by
      exact hz.trans (by simpa using abs_im_le_norm (z + 1))
    have h₁ : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hnorm
    have h₂ : ‖(z + 1)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hnorm'
    have hrec : digamma (z + 2) = digamma z + (z⁻¹ + (z + 1)⁻¹) := by
      simpa [Finset.sum_range_succ] using digamma_apply_add_nat (not_pole him) 2
    have hrec' : ‖digamma z - digamma (z + 2)‖ ≤ 2 := by
      rw [hrec, sub_add_cancel_left, norm_neg]
      exact (norm_add_le _ _).trans (by linarith)
    have htri := norm_add_le (digamma (z + 2) - (Real.log ‖z + 2‖ : ℂ))
      ((Real.log ‖z + 2‖ : ℂ) - (Real.log ‖z‖ : ℂ))
    calc
      _ = ‖(digamma z - digamma (z + 2)) +
          ((digamma (z + 2) - (Real.log ‖z + 2‖ : ℂ)) +
            ((Real.log ‖z + 2‖ : ℂ) - (Real.log ‖z‖ : ℂ)))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [Real.pi_pos])
  · have hright := digamma_right_bound (z := 1 - z) (by simp; linarith)
    have hlog : ‖(Real.log ‖1 - z‖ : ℂ) - (Real.log ‖z‖ : ℂ)‖ ≤ Real.log 3 := by
      have h₁ := norm_sub_le (1 : ℂ) z
      have h₂ := norm_sub_le (1 : ℂ) (1 - z)
      rw [sub_sub_cancel, norm_one] at h₂
      rw [norm_one] at h₁
      apply hlog_bound
      · have h := abs_im_le_norm (1 - z)
        simp only [sub_im, one_im, zero_sub, abs_neg] at h
        exact hz.trans h
      · linarith
      · linarith
    have hnot (n : ℤ) : z ≠ (n : ℂ) := by
      intro he
      apply him
      simpa using congrArg Complex.im he
    have hcot : ‖(Real.pi : ℂ) * cot (Real.pi * z)‖ ≤ 4 * Real.pi := by
      rw [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le, Complex.cot, norm_div]
      rw [mul_comm 4 Real.pi]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      have hs := PeriodicEntire.norm_sin_pi_lower_bound z hz
      have hp : 0 < ‖sin (Real.pi * z)‖ := lt_of_lt_of_le (by positivity) hs
      apply (div_le_iff₀ hp).mpr
      linarith [norm_cos_pi_le z]
    have href := digamma_one_sub hnot
    have htri := norm_sub_le ((Real.log ‖1 - z‖ : ℂ) - (Real.log ‖z‖ : ℂ))
      ((Real.pi : ℂ) * cot (Real.pi * z))
    calc
      _ = ‖(digamma (1 - z) - (Real.log ‖1 - z‖ : ℂ)) +
          (((Real.log ‖1 - z‖ : ℂ) - (Real.log ‖z‖ : ℂ)) -
            (Real.pi : ℂ) * cot (Real.pi * z))‖ := by rw [href]; congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)

-- A relative bound on the logarithmic derivative on a small disk controls every Taylor
-- coefficient at its center by comparison with an exponential.
private lemma derivative_near_exponential (k : ℕ) {f : ℂ → ℂ} {s c : ℂ}
    (hc : c ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hf : ∀ z ∈ Metric.closedBall s ‖c‖⁻¹, AnalyticAt ℂ f z)
    (hne : ∀ z ∈ Metric.closedBall s ‖c‖⁻¹, f z ≠ 0)
    (hlog : ∀ z ∈ Metric.closedBall s ‖c‖⁻¹, ‖logDeriv f z - c‖ ≤ ε * ‖c‖) :
    ‖iteratedDeriv k f s / f s - c ^ k‖ ≤
      (k.factorial * (Real.exp 1 * (2 * ε))) * ‖c‖ ^ k := by
  have hc' := norm_pos_iff.mpr hc
  let r : ℝ := ‖c‖⁻¹
  have hr : 0 < r := inv_pos.mpr hc'
  let D := Metric.closedBall s r
  have hs : s ∈ D := Metric.mem_closedBall_self hr.le
  let g := fun z ↦ f z / f s * exp (-c * (z - s))
  have hg (z : ℂ) (hz : z ∈ D) : AnalyticAt ℂ g z :=
    ((hf z hz).div_const (c := f s)).mul
      (analyticAt_cexp.comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))
  have hg0 : g s = 1 := by simp [g, hne s hs]
  obtain ⟨m, hm, hmmax⟩ := (isCompact_closedBall s r).exists_isMaxOn ⟨s, hs⟩
    (f := fun z ↦ ‖g z‖) (fun z hz ↦ (hg z hz).continuousAt.continuousWithinAt.norm)
  let M := ‖g m‖
  have hM : ∀ z ∈ D, ‖g z‖ ≤ M := fun z hz ↦ hmmax hz
  have hg' (z : ℂ) (hz : z ∈ D) :
      HasDerivAt g ((logDeriv f z - c) * g z) z := by
    have he := ((hasDerivAt_id z).sub_const s).const_mul (-c)
    convert (((hf z hz).differentiableAt.hasDerivAt.div_const (f s)).mul he.cexp) using 1
    · funext w
      rfl
    · dsimp [g, logDeriv_apply]
      field_simp [hne z hz, hne s hs]
      ring
  have hgdist (z : ℂ) (hz : z ∈ D) : ‖g z - 1‖ ≤ ε * M := by
    have H := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ (hg w hw).differentiableAt)
      (C := ε * ‖c‖ * M) (fun w hw ↦ by
        rw [(hg' w hw).deriv, norm_mul]
        exact mul_le_mul (hlog w hw) (hM w hw) (norm_nonneg _) (by positivity))
      (convex_closedBall s r) hs hz
    rw [hg0] at H
    have hz' : ‖z - s‖ ≤ r := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
    refine H.trans ((mul_le_mul_of_nonneg_left hz' (by dsimp [M]; positivity)).trans_eq ?_)
    dsimp [r]
    field_simp
  have hMb : M ≤ 2 := by
    have h := norm_sub_norm_le (g m) (1 : ℂ)
    rw [norm_one] at h
    change M - 1 ≤ _ at h
    nlinarith [hgdist m hm, mul_le_mul_of_nonneg_right hε' (norm_nonneg (g m))]
  let e : ℂ → ℂ := fun z ↦ exp (c * (z - s))
  have heA (z : ℂ) : AnalyticAt ℂ e z :=
    analyticAt_cexp.comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  let p : ℂ → ℂ := fun z ↦ f z / f s - e z
  have hpA : AnalyticOnNhd ℂ p (closure (Metric.ball s r)) := fun z hz ↦
    ((hf z (Metric.closure_ball_subset_closedBall hz)).div_const (c := f s)).sub (heA z)
  have hp (z : ℂ) (hz : z ∈ Metric.sphere s r) : ‖p z‖ ≤ Real.exp 1 * (2 * ε) := by
    have hzD : z ∈ D := Metric.sphere_subset_closedBall hz
    have hnorm : ‖c * (z - s)‖ ≤ 1 := by
      have hnorm : ‖z - s‖ = r := by simpa only [dist_eq_norm] using Metric.mem_sphere.mp hz
      rw [norm_mul, hnorm]
      exact (mul_inv_cancel₀ hc'.ne').le
    have he : ‖e z‖ ≤ Real.exp 1 := by
      change ‖exp (c * (z - s))‖ ≤ _
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((re_le_norm _).trans hnorm)
    have heq : p z = e z * (g z - 1) := by
      dsimp [p, e, g]
      rw [neg_mul, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero]
    rw [heq, norm_mul]
    exact mul_le_mul he ((hgdist z hzD).trans (by nlinarith))
      (norm_nonneg _) (Real.exp_pos 1).le
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
    hpA.differentiableOn.diffContOnCl hp
  have heD : iteratedDeriv k e s = c ^ k := by
    have he := congrFun (iteratedDeriv_comp_sub_const k (fun w : ℂ ↦ exp (c * w)) s) s
    change iteratedDeriv k e s = iteratedDeriv k (fun w ↦ exp (c * w)) (s - s) at he
    rw [he, iteratedDeriv_cexp_const_mul]
    simp
  change ‖iteratedDeriv k (fun z ↦ f z / f s - e z) s‖ ≤ _ at hd
  rw [iteratedDeriv_fun_sub ((hf s hs).contDiffAt.div_const _) (heA s).contDiffAt,
    iteratedDeriv_div_const, heD] at hd
  simpa only [r, inv_pow, div_inv_eq_mul] using hd

private lemma derivative_norm_bounds (k : ℕ) {f : ℂ → ℂ} {s c : ℂ}
    (hc : c ≠ 0)
    (hf : ∀ z ∈ Metric.closedBall s ‖c‖⁻¹, AnalyticAt ℂ f z)
    (hne : ∀ z ∈ Metric.closedBall s ‖c‖⁻¹, f z ≠ 0)
    (hlog : ∀ z ∈ Metric.closedBall s ‖c‖⁻¹,
      ‖logDeriv f z - c‖ ≤ (1 / (4 * k.factorial * Real.exp 1)) * ‖c‖) :
    ‖f s‖ * ‖c‖ ^ k / 2 ≤ ‖iteratedDeriv k f s‖ ∧
      ‖iteratedDeriv k f s‖ ≤ 2 * ‖f s‖ * ‖c‖ ^ k := by
  have hk : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hE : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hδ : (1 / (4 * k.factorial * Real.exp 1) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hd := derivative_near_exponential k hc (by positivity) hδ hf hne hlog
  have hscalar : ((k.factorial : ℝ) * (Real.exp 1 *
      (2 * (1 / (4 * k.factorial * Real.exp 1))))) = 1 / 2 := by
    field_simp
    ring
  rw [hscalar] at hd
  have hs : 0 < ‖f s‖ := norm_pos_iff.mpr (hne s (Metric.mem_closedBall_self (by positivity)))
  have hl := norm_sub_norm_le (c ^ k) (iteratedDeriv k f s / f s)
  have hu := norm_sub_norm_le (iteratedDeriv k f s / f s) (c ^ k)
  rw [norm_sub_rev, norm_pow, norm_div] at hl
  rw [norm_pow, norm_div] at hu
  have hl' : ‖c‖ ^ k / 2 ≤ ‖iteratedDeriv k f s‖ / ‖f s‖ := by linarith
  have hu' : ‖iteratedDeriv k f s‖ / ‖f s‖ ≤ 2 * ‖c‖ ^ k := by
    linarith [pow_nonneg (norm_nonneg c) k]
  constructor
  · have h := (le_div_iff₀ hs).mp hl'
    convert h using 1
    ring
  · have h := (div_le_iff₀ hs).mp hu'
    convert h using 1
    ring

private noncomputable def gammaLeft (F : SelbergClassFunction) (j : Fin F.r) (s : ℂ) : ℂ :=
  (F.lam j : ℂ) * s + F.mu j

private noncomputable def gammaRight (F : SelbergClassFunction) (j : Fin F.r) (s : ℂ) : ℂ :=
  (F.lam j : ℂ) * (1 - s) + conj (F.mu j)

private lemma gammaRight_im (F : SelbergClassFunction) (j : Fin F.r) (s : ℂ) :
    (gammaRight F j s).im = -(gammaLeft F j s).im := by
  simp [gammaRight, gammaLeft, mul_im]
  ring

private noncomputable def conductor (F : SelbergClassFunction) (s : ℂ) : ℂ :=
  exp ((1 - 2 * s) * (Real.log F.Q : ℂ))

private noncomputable def gammaRatio (F : SelbergClassFunction) (j : Fin F.r) (s : ℂ) : ℂ :=
  Gamma (gammaRight F j s) / Gamma (gammaLeft F j s)

private lemma value_eq_reflection (F : SelbergClassFunction) {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1)
    (hp : ∀ j, (gammaLeft F j s).im ≠ 0) :
    F.toFun s =
      F.omega * (conductor F s * (reflected F.toFun s * ∏ j, gammaRatio F j s)) := by
  have hcpow (w : ℂ) : (F.Q : ℂ) ^ w = exp ((Real.log F.Q : ℂ) * w) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr F.Q_pos.ne'), ← ofReal_log F.Q_pos.le]
  have hconj (j : Fin F.r) :
      conj ((F.lam j : ℂ) * (1 - conj s) + F.mu j) = gammaRight F j s := by
    simp [gammaRight]
  have h := F.functionalEquation s h₀ h₁ fun j n ↦
    ⟨not_pole (hp j) n, fun h ↦ by
      have he := congrArg (fun w : ℂ ↦ conj w) h
      simp only [hconj, map_neg, map_natCast] at he
      exact not_pole (by rw [gammaRight_im]; exact neg_ne_zero.mpr (hp j)) n he⟩
  simp only [map_mul, map_prod, ← Gamma_conj, hconj] at h
  have hprod : (∏ j, Gamma (gammaLeft F j s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Gamma_ne_zero (not_pole (hp j))
  have hexp : conj ((F.Q : ℂ) ^ (1 - conj s)) =
      conductor F s * (F.Q : ℂ) ^ s := by
    rw [hcpow, hcpow, conductor, ← exp_conj, ← exp_add]
    congr 1
    simp only [map_mul, conj_ofReal, map_sub, map_one, conj_conj]
    ring
  change F.toFun s * (F.Q : ℂ) ^ s * (∏ j, Gamma (gammaLeft F j s)) = _ at h
  rw [hexp] at h
  simp only [gammaRatio, Finset.prod_div_distrib]
  have hq : (F.Q : ℂ) ^ s ≠ 0 := by rw [hcpow]; exact exp_ne_zero _
  apply mul_right_cancel₀ (mul_ne_zero hq hprod)
  have href : conj (F.toFun (1 - conj s)) = reflected F.toFun s := rfl
  rw [href] at h
  calc
    _ = F.toFun s * (F.Q : ℂ) ^ s * (∏ j, Gamma (gammaLeft F j s)) := by ring
    _ = _ := h
    _ = _ := by field_simp

private lemma height_for_gamma (F : SelbergClassFunction) (B : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ s : ℂ, T ≤ |s.im| →
      ∀ j, B ≤ |(gammaLeft F j s).im| ∧ B ≤ |(gammaRight F j s).im| := by
  let T := 2 + ∑ j : Fin F.r, max 0 ((B + |(F.mu j).im|) / F.lam j)
  have hT : 2 ≤ T := by
    dsimp [T]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (fun j (_ : j ∈ Finset.univ) ↦ le_max_left 0 ((B + |(F.mu j).im|) / F.lam j))]
  refine ⟨T, hT, fun s hs j ↦ ?_⟩
  have hterm : (B + |(F.mu j).im|) / F.lam j ≤ |s.im| := by
    have hm := Finset.single_le_sum
      (f := fun j : Fin F.r ↦ max 0 ((B + |(F.mu j).im|) / F.lam j))
      (fun i _ ↦ le_max_left _ _) (Finset.mem_univ j)
    have h' := (le_max_right 0 ((B + |(F.mu j).im|) / F.lam j)).trans hm
    dsimp [T] at hs
    linarith
  have h := (div_le_iff₀ (F.lam_pos j)).mp hterm
  have hu : (gammaLeft F j s).im = F.lam j * s.im + (F.mu j).im := by
    simp [gammaLeft, mul_im]
  have habs := abs_sub (F.lam j * s.im + (F.mu j).im) (F.mu j).im
  rw [add_sub_cancel_right, abs_mul, abs_of_pos (F.lam_pos j)] at habs
  rw [gammaRight_im, abs_neg, hu]
  exact ⟨by linarith, by linarith⟩

private lemma logDeriv_value_eq (F : SelbergClassFunction) {s : ℂ} (hs : s.re < 0)
    (hp : ∀ j, (gammaLeft F j s).im ≠ 0) (hf : reflected F.toFun s ≠ 0) :
    logDeriv F.toFun s = -2 * (Real.log F.Q : ℂ) + logDeriv (reflected F.toFun) s -
      ∑ j, (F.lam j : ℂ) * (digamma (gammaRight F j s) + digamma (gammaLeft F j s)) := by
  have hp' (j : Fin F.r) : (gammaRight F j s).im ≠ 0 := by
    rw [gammaRight_im]
    exact neg_ne_zero.mpr (hp j)
  have hu (j : Fin F.r) : HasDerivAt (gammaLeft F j) (F.lam j : ℂ) s := by
    unfold gammaLeft
    simpa only [mul_one, id_eq] using ((hasDerivAt_id s).const_mul (F.lam j : ℂ)).add_const (F.mu j)
  have hv (j : Fin F.r) : HasDerivAt (gammaRight F j) (-(F.lam j : ℂ)) s := by
    unfold gammaRight
    simpa only [mul_neg, mul_one, id_eq] using
      (((hasDerivAt_id s).const_sub (1 : ℂ)).const_mul (F.lam j : ℂ)).add_const (conj (F.mu j))
  have hU (j) : DifferentiableAt ℂ (fun z ↦ Gamma (gammaLeft F j z)) s :=
    (differentiableAt_Gamma _ (not_pole (hp j))).comp s (hu j).differentiableAt
  have hV (j) : DifferentiableAt ℂ (fun z ↦ Gamma (gammaRight F j z)) s :=
    (differentiableAt_Gamma _ (not_pole (hp' j))).comp s (hv j).differentiableAt
  have hR (j) : gammaRatio F j s ≠ 0 :=
    div_ne_zero (Gamma_ne_zero (not_pole (hp' j))) (Gamma_ne_zero (not_pole (hp j)))
  have hd (j) : DifferentiableAt ℂ (gammaRatio F j) s :=
    (hV j).div (hU j) (Gamma_ne_zero (not_pole (hp j)))
  have hld (j) : logDeriv (gammaRatio F j) s =
      -((F.lam j : ℂ) * (digamma (gammaRight F j s) + digamma (gammaLeft F j s))) := by
    unfold gammaRatio
    rw [logDeriv_fun_div s (f := fun z ↦ Gamma (gammaRight F j z))
      (g := fun z ↦ Gamma (gammaLeft F j z)) (Gamma_ne_zero (not_pole (hp' j)))
      (Gamma_ne_zero (not_pole (hp j))) (hV j) (hU j),
      (hv j).logDeriv_Gamma (not_pole (hp' j)), (hu j).logDeriv_Gamma (not_pole (hp j))]
    ring
  have homega : F.omega ≠ 0 := by
    intro h
    have := F.norm_omega
    rw [h, norm_zero] at this
    norm_num at this
  have hopen : IsOpen {w : ℂ | w.re < 0 ∧ ∀ j, (gammaLeft F j w).im ≠ 0} := by
    rw [show {w : ℂ | w.re < 0 ∧ ∀ j, (gammaLeft F j w).im ≠ 0} =
      {w : ℂ | w.re < 0} ∩ ⋂ j, {w : ℂ | (gammaLeft F j w).im ≠ 0} by ext w; simp]
    refine (isOpen_lt continuous_re continuous_const).inter (isOpen_iInter_of_finite fun j ↦ ?_)
    apply isOpen_ne_fun
    · unfold gammaLeft
      fun_prop
    · exact continuous_const
  have heq : F.toFun =ᶠ[𝓝 s]
      fun z ↦ F.omega * (conductor F z * (reflected F.toFun z * ∏ j, gammaRatio F j z)) := by
    filter_upwards [hopen.mem_nhds ⟨hs, hp⟩] with z hz
    have hzre : z.re < 0 := hz.1
    exact value_eq_reflection F
      (fun h ↦ by rw [h, zero_re] at hzre; linarith)
      (fun h ↦ by rw [h, one_re] at hzre; linarith) hz.2
  have hprod : (∏ j, gammaRatio F j s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hR j
  have hprodD : DifferentiableAt ℂ (fun z ↦ ∏ j, gammaRatio F j z) s :=
    by fun_prop
  have hfD := (reflected_analyticAt F hs).differentiableAt
  have hc : HasDerivAt (conductor F)
      (conductor F s * (-2 * (Real.log F.Q : ℂ))) s := by
    unfold conductor
    simpa only [id_eq, mul_one, mul_neg, neg_mul] using
      ((((hasDerivAt_id s).const_mul (2 : ℂ)).const_sub (1 : ℂ)).mul_const
        (Real.log F.Q : ℂ)).cexp
  have hcne : conductor F s ≠ 0 := exp_ne_zero _
  have hclog : logDeriv (conductor F) s = -2 * (Real.log F.Q : ℂ) := by
    rw [logDeriv_apply, hc.deriv, mul_div_cancel_left₀ _ hcne]
  rw [(logDeriv_congr_nhds heq).eq_of_nhds, logDeriv_const_mul s _ homega,
    logDeriv_fun_mul s (f := conductor F)
      (g := fun z ↦ reflected F.toFun z * ∏ j, gammaRatio F j z) hcne (mul_ne_zero hf hprod)
      hc.differentiableAt (hfD.mul hprodD),
    logDeriv_fun_mul s (f := reflected F.toFun) (g := fun z ↦ ∏ j, gammaRatio F j z)
      hf hprod hfD hprodD, hclog,
    logDeriv_fun_prod (f := gammaRatio F) (x := s) (fun j _ ↦ hR j) (fun j _ ↦ hd j)]
  simp_rw [hld, Finset.sum_neg_distrib]
  ring

private lemma norm_conductor (F : SelbergClassFunction) (s : ℂ) :
    ‖conductor F s‖ = Real.exp ((1 - 2 * s.re) * Real.log F.Q) := by
  simp [conductor, Complex.norm_exp, mul_re, sub_re]

private lemma gamma_log_norm_deriv (t : ℝ) (ht : t ≠ 0) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.log ‖Gamma ((u : ℂ) + (t : ℂ) * I)‖)
      (digamma ((x : ℂ) + (t : ℂ) * I)).re x := by
  let w : ℂ := (x : ℂ) + (t : ℂ) * I
  have hw : w.im ≠ 0 := by simpa [w, mul_im] using ht
  have hΓ := Gamma_ne_zero (not_pole hw)
  have h := (differentiableAt_Gamma w (not_pole hw)).hasDerivAt
  have h₁ : HasDerivAt (fun z : ℂ ↦ Gamma (z + (t : ℂ) * I)) (deriv Gamma w) (x : ℂ) := by
    simpa only [Function.comp_def, mul_one, id_eq] using
      h.comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const ((t : ℂ) * I))
  have h₂ := h₁.comp_ofReal.div_const (Gamma w)
  have h₃ := h₂.clog_real (by simpa only [w, div_self hΓ] using one_mem_slitPlane)
  have h₄ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h₃
  convert h₄.add_const (Real.log ‖Gamma w‖) using 1
  · funext u
    change _ = (log (Gamma ((u : ℂ) + (t : ℂ) * I) / Gamma w)).re + _
    rw [log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr (Gamma_ne_zero (not_pole (by
      simpa [mul_im] using ht)))) (norm_ne_zero_iff.mpr hΓ)]
    ring
  · change _ = (deriv Gamma w / Gamma w / (Gamma w / Gamma w)).re
    simp [digamma_def, logDeriv_apply, w, div_self hΓ]

private lemma gammaRatio_lower (F : SelbergClassFunction) (j : Fin F.r) {s : ℂ}
    (hs : s.re ≤ 0) {C L : ℝ} (hC : ∀ z : ℂ, 1 ≤ |z.im| →
      ‖digamma z - (Real.log ‖z‖ : ℂ)‖ ≤ C)
    (ht : max 1 (Real.exp (L + C)) ≤ |(gammaLeft F j s).im|) :
    Real.exp (L * (F.lam j * (1 - 2 * s.re))) ≤ ‖gammaRatio F j s‖ := by
  let x := (gammaLeft F j s).re
  let y := (gammaRight F j s).re
  let t := (gammaLeft F j s).im
  have ht₁ : 1 ≤ |t| := (le_max_left ..).trans ht
  have ht₀ : t ≠ 0 := by intro h; rw [h, abs_zero] at ht₁; linarith
  have hyx : y - x = F.lam j * (1 - 2 * s.re) := by
    simp [x, y, gammaRight, gammaLeft, mul_re]
    ring
  have hxy : x ≤ y := by
    have h : 0 ≤ F.lam j * (1 - 2 * s.re) :=
      mul_nonneg (F.lam_pos j).le (by linarith)
    linarith
  let g : ℝ → ℝ := fun u ↦ Real.log ‖Gamma ((u : ℂ) + (t : ℂ) * I)‖
  have hdiff (u : ℝ) := gamma_log_norm_deriv t ht₀ u
  have hder (u : ℝ) : L ≤ deriv g u := by
    rw [(hdiff u).deriv]
    let z : ℂ := (u : ℂ) + (t : ℂ) * I
    have him : z.im = t := by simp [z, mul_im]
    have hnorm : Real.exp (L + C) ≤ ‖z‖ := by
      exact ((le_max_right ..).trans ht).trans (by simpa only [him] using abs_im_le_norm z)
    have hlog := Real.log_le_log (Real.exp_pos _) hnorm
    rw [Real.log_exp] at hlog
    have hd : ‖(Real.log ‖z‖ : ℂ) - digamma z‖ ≤ C := by
      rw [norm_sub_rev]
      apply hC z
      rwa [him]
    have h := (re_le_norm ((Real.log ‖z‖ : ℂ) - digamma z)).trans hd
    simp only [sub_re, ofReal_re] at h
    change L ≤ (digamma z).re
    linarith
  have h := mul_sub_le_image_sub_of_le_deriv (fun u ↦ (hdiff u).differentiableAt) hder hxy
  have hL : (x : ℂ) + (t : ℂ) * I = gammaLeft F j s := by
    apply Complex.ext
    · simp [x, mul_re]
    · simp [t, mul_im]
  have hR : (y : ℂ) + (t : ℂ) * I = conj (gammaRight F j s) := by
    apply Complex.ext <;> simp [y, t, mul_im, mul_re, gammaRight_im]
  change _ ≤ Real.log ‖Gamma ((y : ℂ) + (t : ℂ) * I)‖ -
    Real.log ‖Gamma ((x : ℂ) + (t : ℂ) * I)‖ at h
  rw [hyx, hL, hR, Gamma_conj, Complex.norm_conj] at h
  have ht' : (gammaRight F j s).im ≠ 0 := by rw [gammaRight_im]; exact neg_ne_zero.mpr ht₀
  rw [← Real.log_div (norm_ne_zero_iff.mpr (Gamma_ne_zero (not_pole ht')))
    (norm_ne_zero_iff.mpr (Gamma_ne_zero (not_pole ht₀)))] at h
  have he := Real.exp_le_exp.mpr h
  rwa [Real.exp_log (div_pos (norm_pos_iff.mpr (Gamma_ne_zero (not_pole ht')))
    (norm_pos_iff.mpr (Gamma_ne_zero (not_pole ht₀)))), ← norm_div] at he

private lemma value_norm_lower (F : SelbergClassFunction) (hr : 0 < F.r) :
    ∃ E T : ℝ, E ≤ -2 ∧ 2 ≤ T ∧ ∀ s : ℂ, s.re ≤ E → T ≤ |s.im| →
      Real.exp (1 - 2 * s.re) / 2 ≤ ‖F.toFun s‖ := by
  let S : ℝ := ∑ j, F.lam j
  let j : Fin F.r := ⟨0, hr⟩
  have hS : 0 < S := (F.lam_pos j).trans_le
    (Finset.single_le_sum (fun i _ ↦ (F.lam_pos i).le) (Finset.mem_univ j))
  let L := (1 - Real.log F.Q) / S
  have hL : Real.log F.Q + L * S = 1 := by
    dsimp [L]
    field_simp
    ring
  obtain ⟨C, hC⟩ := digamma_bound
  obtain ⟨T, hT, hheight⟩ := height_for_gamma F (max 1 (Real.exp (L + C)))
  obtain ⟨E, hE, hf⟩ := reflected_value_near_one F (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨E - 1, T, by linarith, hT, fun s hs ht ↦ ?_⟩
  have hsr : s.re < 0 := by linarith
  have hne (j) : (gammaLeft F j s).im ≠ 0 := by
    have h := (le_max_left ..).trans (hheight s ht j).1
    intro hz
    rw [hz, abs_zero] at h
    linarith
  have hval := value_eq_reflection F (s := s)
    (fun h ↦ by rw [h, zero_re] at hsr; linarith)
    (fun h ↦ by rw [h, one_re] at hsr; linarith) hne
  have hval' : 1 / 2 ≤ ‖reflected F.toFun s‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (reflected F.toFun s)
    rw [norm_sub_rev, norm_one] at h
    linarith [hf s (by linarith)]
  have hprod : Real.exp (L * ((1 - 2 * s.re) * S)) ≤ ∏ j, ‖gammaRatio F j s‖ := by
    calc
      _ = ∏ j : Fin F.r, Real.exp (L * (F.lam j * (1 - 2 * s.re))) := by
        rw [← Real.exp_sum]
        congr 1
        simp only [← Finset.mul_sum, mul_comm (F.lam _), S]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
        (fun j _ ↦ gammaRatio_lower F j hsr.le hC (hheight s ht j).1)
  have he : Real.exp ((1 - 2 * s.re) * Real.log F.Q) *
      Real.exp (L * ((1 - 2 * s.re) * S)) = Real.exp (1 - 2 * s.re) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination (1 - 2 * s.re) * hL
  rw [hval, norm_mul, F.norm_omega, one_mul, norm_mul, norm_conductor, norm_mul, norm_prod,
    ← he]
  have hb := mul_le_mul hval' hprod (by positivity) (norm_nonneg (reflected F.toFun s))
  nlinarith [mul_le_mul_of_nonneg_left hb
    (Real.exp_pos ((1 - 2 * s.re) * Real.log F.Q)).le]

private lemma abs_log_norm_sub_le {u v : ℂ} (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖)
    {A : ℝ} (hA : 0 ≤ A) (h : ‖u - v‖ ≤ A) :
    ‖(Real.log ‖u‖ : ℂ) - (Real.log ‖v‖ : ℂ)‖ ≤ Real.log (1 + A) := by
  have h₁ := norm_sub_norm_le u v
  have h₂ := norm_sub_norm_le v u
  rw [norm_sub_rev] at h₂
  rw [← Complex.ofReal_sub, Complex.norm_real]
  apply abs_log_sub_log_le (by linarith) (by linarith) _ _ (by linarith)
  · nlinarith
  · nlinarith

private noncomputable def slope (F : SelbergClassFunction) (s : ℂ) : ℝ :=
  -2 * Real.log F.Q - ∑ j, F.lam j *
    (Real.log ‖gammaLeft F j s‖ + Real.log ‖gammaRight F j s‖)

private lemma logDeriv_near_slope (F : SelbergClassFunction) :
    ∃ E T B : ℝ, E ≤ -2 ∧ 2 ≤ T ∧ 0 ≤ B ∧
      ∀ s z : ℂ, s.re ≤ E → T ≤ |s.im| → ‖z - s‖ ≤ 1 →
        F.toFun z ≠ 0 ∧ ‖logDeriv F.toFun z - (slope F s : ℂ)‖ ≤ B := by
  obtain ⟨E, hE, hF⟩ := logDeriv_reflected_small F (by norm_num : (0 : ℝ) < 1)
  obtain ⟨T, hT, ht⟩ := height_for_gamma F 1
  obtain ⟨C, hC⟩ := digamma_bound
  let B := 1 + ∑ j, F.lam j * (2 * (C + Real.log (1 + F.lam j)))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC I (by simp))
  have hb : 0 ≤ B := by
    have h j : 0 ≤ F.lam j * (2 * (C + Real.log (1 + F.lam j))) := by
      have := F.lam_pos j
      have := Real.log_nonneg (by linarith : 1 ≤ 1 + F.lam j)
      positivity
    dsimp [B]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ h j)
  refine ⟨E - 1, T + 1, B, by linarith, by linarith, hb, fun s z hs hsi hd ↦ ?_⟩
  have hzr : z.re ≤ E := by
    have h := (re_le_norm (z - s)).trans hd
    rw [sub_re] at h
    linarith
  have hzi : T ≤ |z.im| := by
    have h₁ := (abs_im_le_norm (z - s)).trans hd
    have h₂ := abs_add_le z.im (s.im - z.im)
    have he : z.im + (s.im - z.im) = s.im := by ring
    rw [he, abs_sub_comm s.im z.im] at h₂
    rw [sub_im] at h₁
    linarith
  have hsr := ht s (by linarith : T ≤ |s.im|)
  have hz := ht z hzi
  have him (j) : (gammaLeft F j z).im ≠ 0 := by
    intro h
    have h' := (hz j).1
    rw [h, abs_zero] at h'
    linarith
  have him' (j) : (gammaRight F j z).im ≠ 0 := by
    rw [gammaRight_im]
    exact neg_ne_zero.mpr (him j)
  obtain ⟨hFne, hFb⟩ := hF z hzr
  have heq := value_eq_reflection F (s := z)
    (fun h ↦ by rw [h, zero_re] at hzr; linarith)
    (fun h ↦ by rw [h, one_re] at hzr; linarith) him
  have homega : F.omega ≠ 0 := (norm_pos_iff.mp (by rw [F.norm_omega]; exact zero_lt_one))
  refine ⟨?_, ?_⟩
  · rw [heq]
    refine mul_ne_zero homega (mul_ne_zero (exp_ne_zero _) (mul_ne_zero hFne ?_))
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      div_ne_zero (Gamma_ne_zero (not_pole (him' j))) (Gamma_ne_zero (not_pole (him j)))
  have hdiff₁ (j) : ‖gammaLeft F j z - gammaLeft F j s‖ ≤ F.lam j := by
    have he : gammaLeft F j z - gammaLeft F j s = (F.lam j : ℂ) * (z - s) := by
      unfold gammaLeft
      ring
    rw [he, norm_mul, Complex.norm_of_nonneg (F.lam_pos j).le]
    simpa using mul_le_mul_of_nonneg_left hd (F.lam_pos j).le
  have hdiff₂ (j) : ‖gammaRight F j z - gammaRight F j s‖ ≤ F.lam j := by
    have he : gammaRight F j z - gammaRight F j s = -((F.lam j : ℂ) * (z - s)) := by
      unfold gammaRight
      ring
    rw [he, norm_neg, norm_mul, Complex.norm_of_nonneg (F.lam_pos j).le]
    simpa using mul_le_mul_of_nonneg_left hd (F.lam_pos j).le
  have hbound {u v : ℂ} {A : ℝ} (hu : 1 ≤ |u.im|) (hv : 1 ≤ |v.im|) (hA : 0 ≤ A)
      (h : ‖u - v‖ ≤ A) :
      ‖digamma u - (Real.log ‖v‖ : ℂ)‖ ≤ C + Real.log (1 + A) := by
    have h₁ := hC u hu
    have h₂ := abs_log_norm_sub_le (hu.trans (abs_im_le_norm u)) (hv.trans (abs_im_le_norm v)) hA h
    calc
      _ = ‖(digamma u - (Real.log ‖u‖ : ℂ)) +
        ((Real.log ‖u‖ : ℂ) - (Real.log ‖v‖ : ℂ))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  let g : Fin F.r → ℂ := fun j ↦ (F.lam j : ℂ) *
    ((digamma (gammaRight F j z) - (Real.log ‖gammaRight F j s‖ : ℂ)) +
      (digamma (gammaLeft F j z) - (Real.log ‖gammaLeft F j s‖ : ℂ)))
  have hsum : ‖∑ j, g j‖ ≤ ∑ j, F.lam j * (2 * (C + Real.log (1 + F.lam j))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    dsimp [g]
    rw [norm_mul, Complex.norm_of_nonneg (F.lam_pos j).le]
    apply mul_le_mul_of_nonneg_left _ (F.lam_pos j).le
    have h₁ := hbound (hz j).1 (hsr j).1 (F.lam_pos j).le (hdiff₁ j)
    have h₂ := hbound (hz j).2 (hsr j).2 (F.lam_pos j).le (hdiff₂ j)
    exact (norm_add_le _ _).trans (by linarith)
  have he : logDeriv F.toFun z - (slope F s : ℂ) =
      logDeriv (reflected F.toFun) z - ∑ j, g j := by
    rw [logDeriv_value_eq F (by linarith) him hFne]
    simp only [slope, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_add, g, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hFb hsum)

private lemma slope_large (F : SelbergClassFunction) (hr : 0 < F.r) (B : ℝ) :
    ∃ T : ℝ, ∀ s : ℂ, T ≤ |s.im| → B ≤ -slope F s := by
  let S : ℝ := ∑ j, F.lam j
  let j : Fin F.r := ⟨0, hr⟩
  have hS : 0 < S := (F.lam_pos j).trans_le
    (Finset.single_le_sum (fun i _ ↦ (F.lam_pos i).le) (Finset.mem_univ j))
  let L := (B - 2 * Real.log F.Q) / (2 * S)
  obtain ⟨T, -, ht⟩ := height_for_gamma F (Real.exp L)
  refine ⟨T, fun s hs ↦ ?_⟩
  have hpoint (z : ℂ) (h : Real.exp L ≤ |z.im|) : L ≤ Real.log ‖z‖ := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos L) (h.trans (abs_im_le_norm z))
  have hsum : (2 * L) * S ≤ ∑ j, F.lam j *
      (Real.log ‖gammaLeft F j s‖ + Real.log ‖gammaRight F j s‖) := by
    dsimp only [S]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm (2 * L)]
    apply mul_le_mul_of_nonneg_left _ (F.lam_pos i).le
    linarith [hpoint _ (ht s hs i).1, hpoint _ (ht s hs i).2]
  have he : (2 * L) * S = B - 2 * Real.log F.Q := by
    dsimp [L]
    field_simp
  unfold slope
  linarith

private lemma no_aPoint_left_of_gamma (F : SelbergClassFunction) (hr : 0 < F.r)
    (k : ℕ) (a : ℂ) :
    ∃ E : ℝ, E ≤ 0 ∧ ∃ T : ℝ, ∀ s : ℂ, s.re ≤ E → T ≤ |s.im| →
      iteratedDeriv k F.toFun s ≠ a := by
  let ε : ℝ := 1 / (4 * k.factorial * Real.exp 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨E₁, T₁, B, hE₁, -, hB, hlog⟩ := logDeriv_near_slope F
  obtain ⟨T₂, hsl⟩ := slope_large F hr (max 1 (B / ε))
  obtain ⟨E₃, T₃, hE₃, -, hval⟩ := value_norm_lower F hr
  let E := min (min E₁ E₃) (-Real.log (4 * (‖a‖ + 1)))
  have hE : E ≤ 0 := (min_le_left ..).trans ((min_le_left ..).trans (by linarith))
  refine ⟨E, hE, max T₁ (max T₂ T₃), fun s hs ht ↦ ?_⟩
  have hs₁ : s.re ≤ E₁ := hs.trans ((min_le_left ..).trans (min_le_left ..))
  have hs₃ : s.re ≤ E₃ := hs.trans ((min_le_left ..).trans (min_le_right ..))
  have hsr : s.re ≤ -Real.log (4 * (‖a‖ + 1)) := hs.trans (min_le_right ..)
  have hs₀ : s.re ≤ 0 := by linarith
  have hsl' := hsl s ((le_max_left T₂ T₃).trans ((le_max_right T₁ _).trans ht))
  let c : ℂ := (slope F s : ℂ)
  have hc : slope F s < 0 := by linarith [(le_max_left 1 (B / ε)).trans hsl']
  have hc₀ : c ≠ 0 := ofReal_ne_zero.mpr hc.ne
  have hcn : ‖c‖ = -slope F s := by simp [c, Complex.norm_real, abs_of_neg hc]
  have hc₁ : 1 ≤ ‖c‖ := by rw [hcn]; exact (le_max_left ..).trans hsl'
  have hlog' : B ≤ ε * ‖c‖ := by
    rw [hcn, mul_comm]
    exact (div_le_iff₀ hε).mp ((le_max_right ..).trans hsl')
  have hb (z : ℂ) (hz : z ∈ Metric.closedBall s ‖c‖⁻¹) :
      ‖z - s‖ ≤ 1 := by
    have h := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at h
    exact h.trans (inv_le_one_of_one_le₀ hc₁)
  have ha (z : ℂ) (hz : z ∈ Metric.closedBall s ‖c‖⁻¹) : AnalyticAt ℂ F.toFun z := by
    apply analyticAt_value
    intro h
    have h' := (re_le_norm (z - s)).trans (hb z hz)
    rw [h, sub_re, one_re] at h'
    linarith
  have hnear (z : ℂ) (hz : z ∈ Metric.closedBall s ‖c‖⁻¹) :=
    hlog s z hs₁ ((le_max_left ..).trans ht) (hb z hz)
  have hd := (derivative_norm_bounds k hc₀ ha (fun z hz ↦ (hnear z hz).1)
    (fun z hz ↦ (hnear z hz).2.trans hlog')).1
  have hv := hval s hs₃ ((le_max_right ..).trans ((le_max_right ..).trans ht))
  have hpow : 1 ≤ ‖c‖ ^ k := one_le_pow₀ hc₁
  have hex : 4 * (‖a‖ + 1) ≤ Real.exp (1 - 2 * s.re) := by
    have h := Real.exp_le_exp.mpr
      (by linarith : Real.log (4 * (‖a‖ + 1)) ≤ 1 - 2 * s.re)
    rwa [Real.exp_log (by positivity)] at h
  have hm := mul_le_mul_of_nonneg_left hpow (norm_nonneg (F.toFun s))
  intro he
  rw [he] at hd
  nlinarith

private lemma no_aPoint_left_of_no_gamma (F : SelbergClassFunction) (hr : F.r = 0)
    (k : ℕ) (hk : 1 ≤ k) (a : ℂ) (hF : a ≠ 0 ∨ ∃ n, 2 ≤ n ∧ F.coeff n ≠ 0) :
    ∃ E : ℝ, E ≤ 0 ∧ ∃ T : ℝ, ∀ s : ℂ, s.re ≤ E → T ≤ |s.im| →
      iteratedDeriv k F.toFun s ≠ a := by
  let instEmptyGammaIndex : IsEmpty (Fin F.r) := ⟨fun j ↦ by
    have := j.isLt
    omega⟩
  have hg (s : ℂ) (hs : s.re < 0) : F.toFun s =
      F.omega * (conductor F s * reflected F.toFun s) := by
    have h := value_eq_reflection F (s := s)
      (fun h ↦ by rw [h, zero_re] at hs; linarith)
      (fun h ↦ by rw [h, one_re] at hs; linarith) (fun j ↦ (isEmptyElim j))
    simpa using h
  have hnorm (s : ℂ) (hs : s.re < 0) :
      ‖F.toFun s‖ = Real.exp ((1 - 2 * s.re) * Real.log F.Q) * ‖reflected F.toFun s‖ := by
    rw [hg s hs, norm_mul, F.norm_omega, one_mul, norm_mul, norm_conductor]
  have homega : F.omega ≠ 0 := norm_pos_iff.mp (by rw [F.norm_omega]; exact zero_lt_one)
  by_cases hQ : F.Q = 1
  · let b : ℂ := conj (a / (F.omega * (-1 : ℂ) ^ k))
    have hb : b ≠ 0 ∨ ∃ n, 2 ≤ n ∧ F.coeff n ≠ 0 := hF.imp (fun h ↦ by
      dsimp [b]
      exact (map_ne_zero _).mpr (div_ne_zero h (mul_ne_zero homega
        (pow_ne_zero _ (by norm_num))))) id
    obtain ⟨R, hR, h⟩ := F.exists_no_aPoint_right k hk b hb
    refine ⟨min (-1) (1 - R), (min_le_left ..).trans (by norm_num), 0, fun s hs _ he ↦ ?_⟩
    have hl : s.re < 0 := (hs.trans (min_le_left ..)).trans_lt (by norm_num)
    have heq : F.toFun =ᶠ[𝓝 s] fun z ↦ F.omega * reflected F.toFun z := by
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hl] with z hz
      simpa [conductor, hQ] using hg z hz
    have hd := heq.iteratedDeriv_eq k
    rw [iteratedDeriv_const_mul_field, reflected_iteratedDeriv, he] at hd
    have h' := (div_eq_iff (mul_ne_zero homega (pow_ne_zero k (by norm_num)))).mpr
      (by rw [hd]; unfold reflected; ring : a = conj (iteratedDeriv k F.toFun (1 - conj s)) *
        (F.omega * (-1 : ℂ) ^ k))
    apply h (1 - conj s) (by simp; linarith [hs.trans (min_le_right (-1) (1 - R))])
    dsimp [b]
    rw [h', conj_conj]
  let c : ℂ := (-2 * Real.log F.Q : ℝ)
  have hL : Real.log F.Q ≠ 0 := by
    rcases lt_or_gt_of_ne hQ with h | h
    · exact (Real.log_neg F.Q_pos h).ne
    · exact (Real.log_pos h).ne'
  have hc : c ≠ 0 := ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hL)
  let ε : ℝ := 1 / (4 * k.factorial * Real.exp 1)
  obtain ⟨E₁, hE₁, hlog⟩ := logDeriv_reflected_small F
    (ε := ε * ‖c‖) (by dsimp [ε]; positivity)
  obtain ⟨E₂, hE₂, hval⟩ := reflected_value_near_one F (by norm_num : (0 : ℝ) < 1 / 2)
  let E := min (E₁ - ‖c‖⁻¹) E₂
  have hE : E ≤ -1 := (min_le_right ..).trans hE₂
  have hd (s : ℂ) (hs : s.re ≤ E) :
      ‖F.toFun s‖ * ‖c‖ ^ k / 2 ≤ ‖iteratedDeriv k F.toFun s‖ ∧
        ‖iteratedDeriv k F.toFun s‖ ≤ 2 * ‖F.toFun s‖ * ‖c‖ ^ k := by
    apply derivative_norm_bounds k hc
    · intro z hz
      have hz' := (re_le_norm (z - s)).trans
        (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz)
      rw [sub_re] at hz'
      have hs' : s.re ≤ E₁ - ‖c‖⁻¹ := hs.trans (min_le_left ..)
      apply analyticAt_value
      intro h
      rw [h, one_re] at hz'
      linarith
    · intro z hz
      have hzr := (re_le_norm (z - s)).trans
        (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz)
      rw [sub_re] at hzr
      have hz' : z.re ≤ E₁ := by linarith [hs.trans (min_le_left (E₁ - ‖c‖⁻¹) E₂)]
      rw [hg z (by linarith)]
      exact mul_ne_zero homega (mul_ne_zero (exp_ne_zero _) (hlog z hz').1)
    · intro z hz
      have hzr := (re_le_norm (z - s)).trans
        (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz)
      rw [sub_re] at hzr
      have hz' : z.re ≤ E₁ := by linarith [hs.trans (min_le_left (E₁ - ‖c‖⁻¹) E₂)]
      rw [logDeriv_value_eq F (by linarith) (fun j ↦ isEmptyElim j) (hlog z hz').1]
      simpa [c, ε, add_comm] using (hlog z hz').2
  have href (s : ℂ) (hs : s.re ≤ E) :
      1 / 2 ≤ ‖reflected F.toFun s‖ ∧ ‖reflected F.toFun s‖ ≤ 3 / 2 := by
    have h₁ := norm_sub_norm_le (1 : ℂ) (reflected F.toFun s)
    have h₂ := norm_sub_norm_le (reflected F.toFun s) (1 : ℂ)
    rw [norm_sub_rev, norm_one] at h₁
    rw [norm_one] at h₂
    have h := hval s (hs.trans (min_le_right ..))
    constructor <;> linarith
  by_cases ha : a = 0
  · refine ⟨E, by linarith, 0, fun s hs _ he ↦ ?_⟩
    have hp : 0 < ‖F.toFun s‖ := by
      rw [hnorm s (by linarith [hs.trans hE])]
      exact mul_pos (Real.exp_pos _) (by linarith [(href s hs).1])
    have h := (hd s hs).1
    rw [he, ha, norm_zero] at h
    exact (not_lt_of_ge h) (by positivity)
  let A : ℝ := ‖c‖ ^ k
  have hA : 0 < A := pow_pos (norm_pos_iff.mpr hc) k
  have ht : Tendsto (fun x : ℝ ↦ 1 - 2 * x) atBot atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atBot.mpr ⟨(1 - b) / 2, fun x hx ↦ by linarith⟩
  rcases lt_or_gt_of_ne hQ with hQlt | hQgt
  · have hL' := Real.log_neg F.Q_pos hQlt
    have hlim : Tendsto (fun x : ℝ ↦ Real.exp ((1 - 2 * x) * Real.log F.Q) * (3 * A))
        atBot (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp
        (((tendsto_mul_const_atBot_iff_neg ht).mpr hL') : Tendsto
          (fun x : ℝ ↦ (1 - 2 * x) * Real.log F.Q) atBot atBot)
      simpa only [zero_mul, Function.comp_def] using h.mul_const (3 * A)
    obtain ⟨E', hE'⟩ := eventually_atBot.mp
      (hlim.eventually (eventually_lt_nhds (norm_pos_iff.mpr ha)))
    refine ⟨min E E', (min_le_left ..).trans (by linarith), 0, fun s hs _ he ↦ ?_⟩
    have hsE : s.re ≤ E := hs.trans (min_le_left ..)
    have h := (hd s hsE).2
    rw [he, hnorm s (by linarith [hsE.trans hE])] at h
    have h₁ := mul_le_mul_of_nonneg_left (href s hsE).2 (Real.exp_pos
      ((1 - 2 * s.re) * Real.log F.Q)).le
    have h₂ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ 2 * A)
    have h₃ := hE' s.re (hs.trans (min_le_right ..))
    change ‖a‖ ≤ 2 * (Real.exp ((1 - 2 * s.re) * Real.log F.Q) *
      ‖reflected F.toFun s‖) * A at h
    nlinarith
  · have hlim : Tendsto (fun x : ℝ ↦ Real.exp ((1 - 2 * x) * Real.log F.Q))
        atBot atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_mul_const_atTop_iff_pos ht).mpr (Real.log_pos hQgt))
    obtain ⟨E', hE'⟩ := eventually_atBot.mp
      (tendsto_atTop.mp hlim (4 * (‖a‖ + 1) / A))
    refine ⟨min E E', (min_le_left ..).trans (by linarith), 0, fun s hs _ he ↦ ?_⟩
    have hsE : s.re ≤ E := hs.trans (min_le_left ..)
    have h := (hd s hsE).1
    rw [he, hnorm s (by linarith [hsE.trans hE])] at h
    have h₁ := mul_le_mul_of_nonneg_left (href s hsE).1 (Real.exp_pos
      ((1 - 2 * s.re) * Real.log F.Q)).le
    have h₂ := mul_le_mul_of_nonneg_right h₁ hA.le
    have h₃ := (div_le_iff₀ hA).mp (hE' s.re (hs.trans (min_le_right ..)))
    change (Real.exp ((1 - 2 * s.re) * Real.log F.Q) * ‖reflected F.toFun s‖) * A / 2 ≤ ‖a‖ at h
    nlinarith

/-- **No $a$-points of derivatives far to the left (Lemma 3).** Let $F$ be a function in the
Selberg class with Dirichlet coefficients $a(n)$, let $k \ge 1$, and let $a \in \mathbb{C}$ be such
that $a \ne 0$ or $a(n) \ne 0$ for some $n \ge 2$. Then there are real numbers $E_2 \le 0$ and
$\tau$ such that the $k$-th derivative $F^{(k)}$ satisfies $F^{(k)}(s) \ne a$ for every
$s \in \mathbb{C}$ with $\operatorname{Re} s \le E_2$ and $|\operatorname{Im} s| \ge \tau$.

For $F = 1$ and $a = 0$ every point is a $0$-point, so the hypothesis on $a$ cannot be dropped.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Lemma 3 (`integers-2024-A11-lem-3`). -/
public theorem exists_no_aPoint_left (F : SelbergClassFunction)
    (k : ℕ) (hk : 1 ≤ k) (a : ℂ) (hF : a ≠ 0 ∨ ∃ n, 2 ≤ n ∧ F.coeff n ≠ 0) :
    ∃ E₂ : ℝ, E₂ ≤ 0 ∧ ∃ τ : ℝ, ∀ s : ℂ, s.re ≤ E₂ → τ ≤ |s.im| →
      iteratedDeriv k F.toFun s ≠ a := by
  rcases Nat.eq_zero_or_pos F.r with hr | hr
  · exact no_aPoint_left_of_no_gamma F hr k hk a hF
  · exact no_aPoint_left_of_gamma F hr k a

end MetaMathlibExt.SelbergClassFunction
