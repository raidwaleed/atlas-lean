/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Analysis.Complex.Wiman
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Darboux's coefficient decay theorem

For `F` holomorphic on the open unit disc and continuous on the closed unit disc whose boundary
trace `θ ↦ F (exp (θ * I))` is `C^k`, the Taylor coefficients `a_n` at `0` satisfy
`a_n = o(1 / n^k)` as `n → ∞`.
-/

namespace WantedExt.Combinatorics.DarbouxBoundaryDecayWanted

open Filter Topology Complex MeasureTheory
open scoped Asymptotics Real NNReal

/-- Cauchy integral formula on the unit circle for `wimanTaylorCoefficient F n`:
`a_n = (2π)⁻¹ * ∫ θ in 0..2π, F (exp (θ * I)) * exp (-n * θ * I)`. -/
private lemma wimanTaylorCoefficient_eq_fourier (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hclosed : ContinuousOn F (Metric.closedBall 0 1)) (n : ℕ) :
    Complex.wimanTaylorCoefficient F n =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hdiff : DiffContOnCl ℂ F (Metric.ball 0 ((1 : ℝ≥0) : ℝ)) := by
    refine ⟨by simpa using hF, ?_⟩
    rw [closure_ball (0 : ℂ) (by norm_num)]
    simpa using hclosed
  have hp : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 (1 : ℝ≥0)) 0 (1 : ℝ≥0) :=
    hdiff.hasFPowerSeriesOnBall one_pos
  have hiter : iteratedDeriv n F 0 =
      (n.factorial : ℂ) * cauchyPowerSeries F 0 (1 : ℝ≥0) n (fun _ => 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, hp.iteratedFDeriv_eq_sum_of_completeSpace (fun _ => 1)]
    simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
  have hcoeff : Complex.wimanTaylorCoefficient F n =
      cauchyPowerSeries F 0 (1 : ℝ≥0) n (fun _ => 1) := by
    unfold Complex.wimanTaylorCoefficient
    rw [hiter]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  rw [hcoeff, cauchyPowerSeries_apply]
  simp only [smul_eq_mul, circleIntegral, deriv_circleMap,
    circleMap, zero_add, NNReal.coe_one, Complex.ofReal_one, one_mul, sub_zero, one_div]
  rw [show (2 * Real.pi * Complex.I : ℂ)⁻¹ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.I⁻¹ by
    push_cast; rw [mul_inv_rev, mul_comm]]
  rw [mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hexp_inv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = Complex.exp (-((θ : ℂ) * Complex.I)) :=
    (Complex.exp_neg _).symm
  have hpow : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ n =
      Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [hexp_inv, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hcancel : Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  calc Complex.I⁻¹ * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
        ((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ n *
          ((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ * F (Complex.exp ((θ : ℂ) * Complex.I)))))
      = (Complex.I⁻¹ * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
        (F (Complex.exp ((θ : ℂ) * Complex.I)) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ n) := by
          ring
    _ = F (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [inv_mul_cancel₀ Complex.I_ne_zero, hcancel, hpow, one_mul, one_mul]

/-- The derivative of a periodic function is periodic. -/
private lemma periodic_deriv {g : ℝ → ℂ} {T : ℝ} (hg : Function.Periodic g T) :
    Function.Periodic (deriv g) T := fun x => by
  have h : (fun t => g (t + T)) = g := funext hg
  simpa [h] using (deriv_comp_add_const g T x).symm

/-- The `j`-th derivative of a `2π`-periodic function is `2π`-periodic. -/
private lemma periodic_iteratedDeriv {g : ℝ → ℂ} (hg : Function.Periodic g (2 * Real.pi)) (j : ℕ) :
    Function.Periodic (iteratedDeriv j g) (2 * Real.pi) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact periodic_deriv ih

/-- One step of integration by parts on `[0, 2π]` for a `C^1` `2π`-periodic function against
`exp (-m * θ * I)` (`m ≥ 1`). -/
private lemma integral_ibp_step {h : ℝ → ℂ} (hh : ContDiff ℝ 1 h)
    (hper : Function.Periodic h (2 * Real.pi)) {m : ℕ} (hm : 0 < m) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) =
      (((m : ℂ) * Complex.I)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv h θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hc_ne : (-(m : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hm_ne) Complex.I_ne_zero
  let v : ℝ → ℂ := fun θ => (-(m : ℂ) * Complex.I)⁻¹ * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)
  have hu_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt h (deriv h θ) θ := fun θ _ =>
    (hh.differentiable one_ne_zero θ).hasDerivAt
  have hv_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt v (Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ => by
    have h1 : HasDerivAt (fun t : ℝ => -(m : ℂ) * (t : ℂ) * Complex.I)
        (-(m : ℂ) * Complex.I) θ := by
      have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      simpa using (hid.const_mul (-(m : ℂ))).mul_const Complex.I
    have h2 := (h1.cexp).const_mul (-(m : ℂ) * Complex.I)⁻¹
    refine h2.congr_deriv ?_
    field_simp [hc_ne]
  have hu_int : IntervalIntegrable (deriv h) volume 0 (2 * Real.pi) :=
    (hh.continuous_deriv le_rfl).intervalIntegrable _ _
  have hv_int : IntervalIntegrable
      (fun θ : ℝ => Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) := by
    have hcont : Continuous (fun θ : ℝ => Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    exact hcont.intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu_int hv_int
  have hv_per : v (2 * Real.pi) = v 0 := by
    dsimp only [v]
    congr 1
    have harg : -(m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
        ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp
  have hbdry : h (2 * Real.pi) * v (2 * Real.pi) - h 0 * v 0 = 0 := by
    have hper0 : h (2 * Real.pi) = h 0 := by simpa using hper 0
    rw [hper0, hv_per, sub_self]
  rw [hibp, hbdry, zero_sub]
  have hneg : -(∫ θ in (0 : ℝ)..(2 * Real.pi), deriv h θ * v θ) =
      ((m : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv h θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [v]
    field_simp [hm_ne, Complex.I_ne_zero]
  exact hneg

/-- `k`-fold integration by parts on `[0, 2π]` for a `C^k` `2π`-periodic function. -/
private lemma integral_ibp_iter {g : ℝ → ℂ} {k : ℕ} (hg : ContDiff ℝ k g)
    (hper : Function.Periodic g (2 * Real.pi)) {m : ℕ} (hm : 0 < m) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) =
      (((m : ℂ) * Complex.I)⁻¹) ^ k *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv k g θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_pos k)
    have hderiv_cd : ContDiff ℝ k (deriv g) :=
      (contDiff_succ_iff_deriv.mp hg).2.2
    rw [integral_ibp_step hg1 hper hm, ih hderiv_cd (periodic_deriv hper), ← mul_assoc, ← pow_succ']
    congr 2
    ext θ
    rw [iteratedDeriv_succ']

/-- Riemann–Lebesgue lemma on `[0, 2π]` for a continuous `2π`-periodic function `h : ℝ → ℂ`. -/
private lemma riemann_lebesgue_periodic {h : ℝ → ℂ} (hcont : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) :
    Tendsto (fun n : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h θ * Complex.exp (-((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hunif : UniformContinuousOn h (Set.Icc 0 (3 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (2 * Real.pi)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / min δ Real.pi)
  refine ⟨N, fun n hn => ?_⟩
  set m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set s : ℝ := Real.pi / (m : ℝ)
  have hs_pos : 0 < s := div_pos hpi_pos hm_pos
  have hs_lt_min : s < min δ Real.pi := by
    have hmin_pos : 0 < min δ Real.pi := lt_min hδ_pos hpi_pos
    have hm_gt : Real.pi / min δ Real.pi < (m : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ m))
    rw [div_lt_iff₀ hm_pos]
    have := (div_lt_iff₀ hmin_pos).mp hm_gt
    linarith
  have hs_lt_δ : s < δ := lt_of_lt_of_le hs_lt_min (min_le_left _ _)
  have hs_lt_pi : s < Real.pi := lt_of_lt_of_le hs_lt_min (min_le_right _ _)
  let f : ℝ → ℂ := fun θ => h θ * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ => by
    dsimp only [f]
    rw [hper θ]
    congr 1
    have harg : -(m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        -(m : ℂ) * (θ : ℂ) * Complex.I + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Shift by `s = π / m`: `∫_0^{2π} f(θ) = ∫_0^{2π} f(θ + s) = -∫_0^{2π} h(θ + s) exp(-m θ I)`.
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + s) := by
    rw [intervalIntegral.integral_comp_add_right f s, zero_add, add_comm (2 * Real.pi) s,
      hf_per.intervalIntegral_add_eq s 0, zero_add]
  have hf_shift : ∀ θ : ℝ, f (θ + s) =
      -(h (θ + s) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) := fun θ => by
    dsimp only [f]
    have harg : -(m : ℂ) * ((θ + s : ℝ) : ℂ) * Complex.I =
        -(m : ℂ) * (θ : ℂ) * Complex.I + (-(Real.pi * Complex.I)) := by
      dsimp only [s]
      push_cast
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      field_simp [hm_ne]
      ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have hcont_f : Continuous f :=
    hcont.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hcont_fs : Continuous (fun θ => h (θ + s) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) :=
    (hcont.comp (continuous_id.add continuous_const)).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have h2I : (2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (h θ - h (θ + s)) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := by
    have hneg_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
        -(∫ θ in (0 : ℝ)..(2 * Real.pi),
          h (θ + s) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) := by
      rw [hshift]
      simp_rw [hf_shift]
      exact intervalIntegral.integral_neg
    have hsub : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          h (θ + s) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (h θ - h (θ + s)) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_sub (hcont_f.intervalIntegrable _ _)
        (hcont_fs.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [f]
      ring
    rw [← hsub]
    have h2 : (2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) + ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by ring
    rw [h2]
    nth_rw 2 [hneg_eq]
    ring
  have hbd : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖(h θ - h (θ + s)) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        ε / (2 * Real.pi) := by
    intro θ hθ
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
    have hexp_norm : ‖Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(m : ℂ) * (θ : ℂ) * Complex.I = ((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp_norm, mul_one]
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (3 * Real.pi) := ⟨hθ.1.le, by linarith [hθ.2]⟩
    have hθs_mem : θ + s ∈ Set.Icc (0 : ℝ) (3 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hdist : dist θ (θ + s) < δ := by
      rw [Real.dist_eq, show θ - (θ + s) = -s by ring, abs_neg, abs_of_pos hs_pos]
      exact hs_lt_δ
    have hlt := hδ θ hθ_mem (θ + s) hθs_mem hdist
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hnorm2 : ‖(2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖ ≤ ε := by
    rw [h2I]
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (h θ - h (θ + s)) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)‖
        ≤ (ε / (2 * Real.pi)) * |2 * Real.pi - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = ε := by
          rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          field_simp [hpi_pos.ne']
  rw [dist_zero_right]
  rw [norm_mul, Complex.norm_ofNat] at hnorm2
  linarith

/-- **Darboux's coefficient decay theorem.** Let `F` be holomorphic on the open unit disc and
continuous on the closed unit disc. For a natural number `k`, suppose the angular trace
`θ ↦ F (exp (θ i))` on `ℝ` is `C^k`. This is a real differentiability condition on the trace,
not complex differentiability on or across the boundary. If `a_n` is the ordinary Taylor
coefficient at zero (`Complex.wimanTaylorCoefficient F n`), then `a_n = o(1/n^k)` as
`n → ∞`. The sequence is indexed by `n + 1` to use only positive indices. For `k = 0`, the
comparison sequence is constant one, so the coefficients tend to zero.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge
University Press, 2009, §VI.11, p. 436, Theorem VI.14, Eq. (77), and its proof following
Eq. (78), <https://ac.cs.princeton.edu/home/AC.pdf>. -/
public theorem darboux_taylor_coefficient_isLittleO (F : ℂ → ℂ) (k : ℕ)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (hclosed : ContinuousOn F (Metric.closedBall 0 1))
    (htrace : ContDiff ℝ k (fun θ : ℝ => F (Complex.exp ((θ : ℂ) * Complex.I)))) :
    (fun n : ℕ => Complex.wimanTaylorCoefficient F (n + 1))
      =o[atTop] (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ k)⁻¹) := by
  let g : ℝ → ℂ := fun θ => F (Complex.exp ((θ : ℂ) * Complex.I))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ => by
    dsimp only [g]
    congr 1
    rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hrl := riemann_lebesgue_periodic (htrace.continuous_iteratedDeriv k le_rfl)
    (periodic_iteratedDeriv hg_per k)
  rw [← Asymptotics.isLittleO_norm_left, Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards with n hn
    exfalso
    exact (inv_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))) hn)]
  have hnorm_lim : Tendsto (fun n : ℕ =>
      (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv k g θ * Complex.exp (-((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using (hrl.norm).const_mul (2 * Real.pi)⁻¹
  refine hnorm_lim.congr fun n => ?_
  rw [wimanTaylorCoefficient_eq_fourier F hF hclosed (n + 1),
    integral_ibp_iter htrace hg_per (Nat.succ_pos n)]
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_pow, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
    div_inv_eq_mul, inv_pow]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ k := by positivity
  have hcancel : (((n + 1 : ℕ) : ℝ) ^ k)⁻¹ * ((n + 1 : ℕ) : ℝ) ^ k = 1 := inv_mul_cancel₀ hpos.ne'
  set J : ℝ := ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
    iteratedDeriv k g θ * Complex.exp (-((n + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)‖
  linear_combination -(2 * Real.pi)⁻¹ * J * hcancel

end WantedExt.Combinatorics.DarbouxBoundaryDecayWanted
