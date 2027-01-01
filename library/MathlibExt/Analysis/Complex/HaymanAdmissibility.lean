/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

-- Hayman's admissibility theorem for asymptotic coefficients.
-- Source: Ljuben Mutafchiev, "The Limiting Distribution of the Hook Length
-- of a Randomly Chosen Cell in a Random Young Diagram", arXiv:1906.07169v2,
-- reproducing the Flajolet-Sedgewick Chapter VIII.5 formulation (Hayman 1956).
-- Auxiliary functions and admissibility conditions: tex lines 453-493;
-- coefficient theorem: tex lines 495-506.

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Hayman's coefficient asymptotic

This file defines finite-radius Hayman admissibility and proves the associated saddle-point
coefficient asymptotic. The proof uses Cauchy's coefficient formula for power series on a disk
and the asymptotic of truncated Gaussian integrals.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal NNReal

namespace MetaMathlibExt

open Asymptotics Filter MeasureTheory Metric Set
open scoped Interval Real Topology

/-- **Hayman auxiliary function $A$.** For a function $G : \mathbb{C} \to \mathbb{C}$ and a real
number $r$, $A(r)$ is the real part of $r\,G'(r)/G(r)$, where $G'$ is the complex derivative of
$G$. -/
noncomputable def haymanAuxiliaryA (G : ℂ → ℂ) (r : ℝ) : ℝ :=
  Complex.re (((r : ℂ) * deriv G (r : ℂ) / G (r : ℂ)))

/-- **Hayman auxiliary function $B$.** For a function $G : \mathbb{C} \to \mathbb{C}$ and a real
number $r$, $B(r) = r\,A'(r)$, where $A$ is the Hayman auxiliary function of $G$, viewed as a
real function of $r$, and $A'$ is its derivative. -/
noncomputable def haymanAuxiliaryB (G : ℂ → ℂ) (r : ℝ) : ℝ :=
  r * deriv (haymanAuxiliaryA G) r

/-- **Hayman-admissible function (finite radius).** Let $G : \mathbb{C} \to \mathbb{C}$, let
$R_0$ and $\rho$ be real numbers, write $G'$ for the complex derivative of $G$ and $A$, $B$ for
the Hayman auxiliary functions of $G$, and say that a property holds for $r$ near $\rho$ if there
is $\eta > 0$ such that it holds for every $r \in (R_0, \rho)$ with $r > \rho - \eta$. Then $G$ is
Hayman admissible on $(R_0, \rho)$ when $0 < R_0 < \rho$; $G$ is analytic on the open disk
$|z| < \rho$; for every $r \in (R_0, \rho)$, $G(r)$ is a positive real number and
$r\,G'(r)/G(r)$ is real; $A(r) \to \infty$ and $B(r) \to \infty$ as $r$ tends to $\rho$ within
$(R_0, \rho)$; and there is a function $\delta : \mathbb{R} \to \mathbb{R}$ with
$0 < \delta(r) < \pi$ for $r$ near $\rho$ such that for every $\varepsilon > 0$ and all $r$ near
$\rho$, every real $\theta$ with $|\theta| \le \delta(r)$ satisfies the locality estimate
$$\left|G(re^{i\theta}) - G(r)\,e^{i\theta A(r) - \theta^2 B(r)/2}\right|
\le \varepsilon \left|G(r)\,e^{i\theta A(r) - \theta^2 B(r)/2}\right|,$$
and every real $\theta$ with $\delta(r) \le |\theta| < \pi$ satisfies the decay estimate
$|G(re^{i\theta})| \le \varepsilon\,|G(r)|/\sqrt{B(r)}$.

The capture, locality and decay conditions follow the Flajolet-Sedgewick formulation rather than
the abbreviated maximum-modulus restatement (Jiyou Li, "Asymptotic Estimate for the Multinomial
Coefficients", Journal of Integer Sequences 23 (2020), Article 20.1.3, Lemma [Hayman] `lem2`),
whose maximum-modulus condition is insufficient as stated and is not used. -/
noncomputable def IsHaymanAdmissible (G : ℂ → ℂ) (R0 ρ : ℝ) : Prop :=
  0 < R0 ∧ R0 < ρ ∧
  AnalyticOn ℂ G (Metric.ball (0 : ℂ) ρ) ∧
  (∀ r ∈ Set.Ioo R0 ρ,
    0 < Complex.re (G (r : ℂ)) ∧ Complex.im (G (r : ℂ)) = 0 ∧
    Complex.im (((r : ℂ) * deriv G (r : ℂ) / G (r : ℂ))) = 0) ∧
  Filter.Tendsto (fun r => haymanAuxiliaryA G r)
    (nhdsWithin ρ (Set.Ioo R0 ρ)) Filter.atTop ∧
  Filter.Tendsto (fun r => haymanAuxiliaryB G r)
    (nhdsWithin ρ (Set.Ioo R0 ρ)) Filter.atTop ∧
  ∃ δ : ℝ → ℝ,
    Filter.Eventually (fun r => 0 < δ r ∧ δ r < Real.pi)
      (nhdsWithin ρ (Set.Ioo R0 ρ)) ∧
    (∀ ε : ℝ, 0 < ε →
      Filter.Eventually
        (fun r => ∀ θ : ℝ, |θ| ≤ δ r →
          ‖G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
            G (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) *
              (haymanAuxiliaryA G r : ℂ) -
              ((θ ^ 2 * haymanAuxiliaryB G r / 2 : ℝ) : ℂ))‖ ≤
          ε * ‖G (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) *
            (haymanAuxiliaryA G r : ℂ) -
            ((θ ^ 2 * haymanAuxiliaryB G r / 2 : ℝ) : ℂ))‖)
        (nhdsWithin ρ (Set.Ioo R0 ρ))) ∧
    (∀ ε : ℝ, 0 < ε →
      Filter.Eventually
        (fun r => ∀ θ : ℝ, δ r ≤ |θ| → |θ| < Real.pi →
          ‖G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
          ε * (‖G (r : ℂ)‖ / Real.sqrt (haymanAuxiliaryB G r)))
        (nhdsWithin ρ (Set.Ioo R0 ρ)))

private theorem hayman_powerSeries_coefficient_eq_circleIntegral
    (G : ℂ → ℂ) (coeff : ℕ → ℂ) {ρ r : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r < ρ)
    (hsum : ∀ z : ℂ, ‖z‖ < ρ → HasSum (fun n => coeff n * z ^ n) (G z))
    (n : ℕ) :
    coeff n = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C(0, r), z ^ (-(n : ℤ) - 1) * G z := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ coeff
  let R : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hp : HasFPowerSeriesOnBall G p 0 R := by
    refine ⟨ENNReal.le_of_forall_nnreal_lt fun s hs => ?_, ENNReal.coe_pos.2 hρ, fun {z} hz => ?_⟩
    · have hsρ : (s : ℝ) < ρ := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hs)
      have ht := (hsum (s : ℂ) (by simpa using hsρ)).summable.tendsto_atTop_zero.norm
      apply p.le_radius_of_tendsto
      simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, abs_of_nonneg s.coe_nonneg]
        using ht
    · simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
        hsum z (by simpa only [mem_eball_zero_iff, eNorm_lt_coe] using hz : ‖z‖₊ < R)
  have hd : DifferentiableOn ℂ G (Metric.closedBall 0 r) :=
    hp.differentiableOn.mono fun z hz => by
      have hzR : ‖z‖₊ < R := (mem_closedBall_zero_iff.1 hz).trans_lt hrρ
      simpa only [mem_eball_zero_iff, eNorm_lt_coe] using hzR
  have heq : p = cauchyPowerSeries G 0 r := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries
    (hd.hasFPowerSeriesOnBall (R := ⟨r, hr.le⟩) hr).hasFPowerSeriesAt
  have hcoeff := congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q n fun _ => (1 : ℂ)) heq
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one,
    cauchyPowerSeries_apply] at hcoeff
  rw [hcoeff]
  congr 1
  refine circleIntegral.integral_congr hr.le fun z hz => ?_
  have hz0 : z ≠ 0 := Metric.ne_of_mem_sphere hz hr.ne'
  simp only [sub_zero, one_div]
  rw [← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_neg_one, ← mul_assoc,
    ← zpow_add₀ hz0]
  congr 2

private theorem hayman_powerSeries_coefficient_eq_intervalIntegral
    (G : ℂ → ℂ) (coeff : ℕ → ℂ) {ρ r : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) (hrρ : r < ρ)
    (hsum : ∀ z : ℂ, ‖z‖ < ρ → HasSum (fun n => coeff n * z ^ n) (G z))
    (n : ℕ) :
    coeff n = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (r : ℂ) ^ (-(n : ℤ)) *
      ∫ θ : ℝ in -Real.pi..Real.pi,
        G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) := by
  rw [hayman_powerSeries_coefficient_eq_circleIntegral G coeff hρ hr hrρ hsum n]
  have hF : (fun θ : ℝ => G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ)))) =
        fun θ => G (circleMap 0 r θ) * circleMap 0 1 θ ^ (-(n : ℤ)) := by
    funext θ
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_int_mul,
      mul_comm Complex.I]
    congr 2
    push_cast
    ring
  have hper : Function.Periodic
      (fun θ => G (circleMap 0 r θ) * circleMap 0 1 θ ^ (-(n : ℤ))) (2 * Real.pi) := fun θ => by
    simp only [periodic_circleMap 0 r θ, periodic_circleMap 0 1 θ]
  have h := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  rw [hF, ← h, circleIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hp : circleMap 0 r θ * circleMap 0 r θ ^ (-(n : ℤ) - 1) =
      (r : ℂ) ^ (-(n : ℤ)) * circleMap 0 1 θ ^ (-(n : ℤ)) := by
    rw [← mul_zpow, mul_comm, ← zpow_add_one₀ (circleMap_ne_center hr.ne'), sub_add_cancel]
    simp [circleMap]
  have hI : (2 * Real.pi * Complex.I : ℂ)⁻¹ * Complex.I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    field_simp
    push_cast
    ring
  simp only [deriv_circleMap, smul_eq_mul]
  linear_combination (2 * Real.pi * Complex.I : ℂ)⁻¹ * Complex.I * G (circleMap 0 r θ) * hp +
    (r : ℂ) ^ (-(n : ℤ)) * circleMap 0 1 θ ^ (-(n : ℤ)) * G (circleMap 0 r θ) * hI

private theorem hayman_auxiliaryA_continuousOn
    {G : ℂ → ℂ} {R0 ρ : ℝ} (hR0 : 0 < R0)
    (hG : AnalyticOn ℂ G (ball (0 : ℂ) ρ))
    (hpos : ∀ r ∈ Ioo R0 ρ, 0 < Complex.re (G (r : ℂ))) :
    ContinuousOn (haymanAuxiliaryA G) (Ioo R0 ρ) := by
  have hGn : AnalyticOnNhd ℂ G (ball (0 : ℂ) ρ) :=
    isOpen_ball.analyticOn_iff_analyticOnNhd.mp hG
  have hc : ContinuousOn (fun x : ℝ => (x : ℂ)) (Ioo R0 ρ) := Complex.continuous_ofReal.continuousOn
  have hmaps : MapsTo (fun x : ℝ => (x : ℂ)) (Ioo R0 ρ) (ball (0 : ℂ) ρ) := fun r hr => by
    simpa [mem_ball, abs_of_pos (hR0.trans hr.1)] using hr.2
  exact Complex.continuous_re.comp_continuousOn
    ((hc.mul ((hGn.deriv_of_isOpen isOpen_ball).continuousOn.comp hc hmaps)).div
      (hGn.continuousOn.comp hc hmaps) fun r hr h => by simpa [h] using hpos r hr)

private theorem hayman_saddle_tendsto
    {A : ℝ → ℝ} {R0 ρ : ℝ} {saddle : ℕ → ℝ}
    (hRρ : R0 < ρ) (hcont : ContinuousOn A (Ioo R0 ρ))
    (hA : Tendsto A (𝓝[Ioo R0 ρ] ρ) atTop)
    (hsaddle : ∀ᶠ n : ℕ in atTop, saddle n ∈ Ioo R0 ρ ∧ A (saddle n) = (n : ℝ) ∧
      ∀ r ∈ Ioo R0 ρ, A r = (n : ℝ) → r = saddle n) :
    Tendsto saddle atTop (𝓝[Ioo R0 ρ] ρ) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun c hc => ?_, fun c hc =>
    hsaddle.mono fun n hn => hn.1.2.trans hc⟩, hsaddle.mono fun _ hn => hn.1⟩
  obtain ⟨d, hd, hdρ⟩ := exists_between (max_lt hc hRρ)
  filter_upwards [hsaddle, tendsto_natCast_atTop_atTop.eventually_gt_atTop (A d)] with n hn hnd
  have := right_nhdsWithin_Ioo_neBot hRρ
  have hxd : ∀ᶠ x in 𝓝[Ioo R0 ρ] ρ, d < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hdρ)
  obtain ⟨x, hxI, hdx, hnx⟩ := (eventually_mem_nhdsWithin.and
    (hxd.and (hA.eventually_gt_atTop (n : ℝ)))).exists
  have hsub : Icc d x ⊆ Ioo R0 ρ := fun y hy =>
    ⟨((le_max_right c R0).trans_lt hd).trans_le hy.1, hy.2.trans_lt hxI.2⟩
  obtain ⟨y, hy, hyA⟩ := intermediate_value_Icc hdx.le (hcont.mono hsub) ⟨hnd.le, hnx.le⟩
  rw [← hn.2.2 y (hsub hy) hyA]
  exact ((le_max_left c R0).trans_lt hd).trans_le hy.1

/-- For real $\theta$, $A$ and $q$, $|e^{i\theta A - q}| = e^{-q}$. -/
private theorem hayman_norm_model (θ A q : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ) * (A : ℂ) - (q : ℂ))‖ = Real.exp (-q) := by
  simp [Complex.norm_exp]

/-- For real $\theta$ and a natural number $n$, $|e^{-i\theta n}| = 1$. -/
private theorem hayman_norm_phase (θ : ℝ) (n : ℕ) :
    ‖Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ)))‖ = 1 := by
  simp [Complex.norm_exp]

private theorem hayman_scaled_cutoff_tendsto_of_bound
    {α : Type*} {l : Filter α} (B δ : α → ℝ)
    (hB : Tendsto B l atTop) (hδ : ∀ᶠ a in l, 0 < δ a)
    (hbound : ∀ᶠ a in l,
      Real.sqrt (B a) * Real.exp (-(δ a ^ 2 * B a / 2)) ≤ 2) :
    Tendsto (fun a => δ a * Real.sqrt (B a)) l atTop := by
  refine Filter.tendsto_atTop.2 fun K => ?_
  filter_upwards [hδ, hbound, hB.eventually_gt_atTop ((2 * Real.exp (K ^ 2 / 2)) ^ 2)] with
    a hδa hba hBq
  have hsqrt := (Real.lt_sqrt (by positivity)).2 hBq
  by_contra! hTK
  have hsq : δ a ^ 2 * B a ≤ K ^ 2 := by
    rw [← Real.sq_sqrt ((sq_nonneg _).trans hBq.le), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hTK.le 2
  have h1 : Real.exp (-(K ^ 2 / 2)) ≤ Real.exp (-(δ a ^ 2 * B a / 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (K ^ 2 / 2) * Real.exp (-(K ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (B a)),
    mul_lt_mul_of_pos_right hsqrt (Real.exp_pos (-(K ^ 2 / 2)))]

private theorem hayman_cutoff_scaled_tendsto
    {G : ℂ → ℂ} {R0 ρ : ℝ} {δ : ℝ → ℝ}
    (hpos : ∀ r ∈ Ioo R0 ρ, 0 < Complex.re (G (r : ℂ)))
    (hB : Tendsto (haymanAuxiliaryB G) (𝓝[Ioo R0 ρ] ρ) atTop)
    (hδ : ∀ᶠ r in 𝓝[Ioo R0 ρ] ρ, 0 < δ r ∧ δ r < Real.pi)
    (hloc : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r in 𝓝[Ioo R0 ρ] ρ, ∀ θ : ℝ, |θ| ≤ δ r →
        ‖G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          G (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) *
            (haymanAuxiliaryA G r : ℂ) -
            ((θ ^ 2 * haymanAuxiliaryB G r / 2 : ℝ) : ℂ))‖ ≤
        ε * ‖G (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) *
          (haymanAuxiliaryA G r : ℂ) -
          ((θ ^ 2 * haymanAuxiliaryB G r / 2 : ℝ) : ℂ))‖)
    (hdecay : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r in 𝓝[Ioo R0 ρ] ρ, ∀ θ : ℝ, δ r ≤ |θ| → |θ| < Real.pi →
        ‖G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
        ε * (‖G (r : ℂ)‖ / Real.sqrt (haymanAuxiliaryB G r))) :
    Tendsto (fun r => δ r * Real.sqrt (haymanAuxiliaryB G r))
      (𝓝[Ioo R0 ρ] ρ) atTop := by
  refine hayman_scaled_cutoff_tendsto_of_bound _ _ hB (hδ.mono fun _ h => h.1) ?_
  filter_upwards [self_mem_nhdsWithin, hB.eventually_gt_atTop 0, hδ,
    hloc (1 / 2) (by norm_num), hdecay 1 zero_lt_one] with r hrI hrB hrδ hrloc hrdec
  have habs := abs_of_pos hrδ.1
  have hG : 0 < ‖G (r : ℂ)‖ := norm_pos_iff.2 fun h => by simpa [h] using hpos r hrI
  have hl := hrloc (δ r) habs.le
  have hd := hrdec (δ r) habs.ge (habs.trans_lt hrδ.2)
  have htri := norm_sub_norm_le (G (r : ℂ) * Complex.exp (Complex.I * (δ r : ℂ) *
    (haymanAuxiliaryA G r : ℂ) - ((δ r ^ 2 * haymanAuxiliaryB G r / 2 : ℝ) : ℂ)))
    (G ((r : ℂ) * Complex.exp (Complex.I * (δ r : ℂ))))
  rw [norm_sub_rev, sub_le_iff_le_add] at htri
  have hmain := htri.trans (add_le_add hl hd)
  rw [← sub_le_iff_le_add', show ∀ x : ℝ, x - 1 / 2 * x = x / 2 by intro x; ring,
    div_le_iff₀' two_pos, norm_mul, hayman_norm_model, one_mul, ← mul_div_assoc,
    le_div_iff₀ (Real.sqrt_pos.2 hrB)] at hmain
  exact le_of_mul_le_mul_left (by linarith) hG

private theorem hayman_gaussian_scaled_tendsto
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (b δ : α → ℝ) (hb : Tendsto b l atTop)
    (hscale : Tendsto (fun a => δ a * Real.sqrt (b a)) l atTop) :
    Tendsto
      (fun a => Real.sqrt (b a) *
        ∫ x : ℝ in -δ a..δ a, Real.exp (-(b a / 2) * x ^ 2))
      l (𝓝 (Real.sqrt (2 * Real.pi))) := by
  have h := intervalIntegral_tendsto_integral
    (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num))
    (tendsto_neg_atTop_atBot.comp hscale) hscale
  rw [integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually_gt_atTop 0] with a hba
  have hs : Real.sqrt (b a) ≠ 0 := (Real.sqrt_pos.2 hba).ne'
  rw [Function.comp_apply, ← neg_mul, ← inv_mul_eq_iff_eq_mul₀ hs, ← smul_eq_mul,
    ← intervalIntegral.integral_comp_mul_right
      (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) hs]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [mul_pow, Real.sq_sqrt hba.le]
  ring_nf

private theorem hayman_central_error_scaled_tendsto
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (b δ : α → ℝ) (E : α → ℝ → ℂ)
    (hb : Tendsto b l atTop) (hδ : ∀ᶠ a in l, 0 ≤ δ a)
    (hscale : Tendsto (fun a => δ a * Real.sqrt (b a)) l atTop)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ θ : ℝ, |θ| ≤ δ a →
      ‖E a θ‖ ≤ ε * Real.exp (-(b a / 2) * θ ^ 2)) :
    Tendsto
      (fun a => (Real.sqrt (b a) : ℂ) * ∫ θ : ℝ in -δ a..δ a, E a θ)
      l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hC : 0 < Real.sqrt (2 * Real.pi) + 1 := by positivity
  filter_upwards [hδ, hE _ (div_pos hε hC), (hayman_gaussian_scaled_tendsto b δ hb
    hscale).eventually_lt_const (lt_add_one _)] with a hδa hEa hGauss
  have hInt := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -δ a ≤ δ a)
    (Eventually.of_forall fun θ hθ => hEa θ (abs_le.2 ⟨hθ.1.le, hθ.2⟩))
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at hInt
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (b a) * _ := mul_le_mul_of_nonneg_left hInt (Real.sqrt_nonneg _)
    _ = ε / (Real.sqrt (2 * Real.pi) + 1) * (Real.sqrt (b a) *
        ∫ θ : ℝ in -δ a..δ a, Real.exp (-(b a / 2) * θ ^ 2)) := by ring
    _ < _ := mul_lt_mul_of_pos_left hGauss (div_pos hε hC)
    _ = ε := div_mul_cancel₀ ε hC.ne'

private theorem hayman_tail_scaled_tendsto
    {α : Type*} {l : Filter α}
    (b δ : α → ℝ) (H : α → ℝ → ℂ)
    (hb : Tendsto b l atTop)
    (hδ : ∀ᶠ a in l, 0 ≤ δ a ∧ δ a < Real.pi)
    (hH : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ θ : ℝ,
      δ a ≤ |θ| → |θ| < Real.pi →
        ‖H a θ‖ ≤ ε / Real.sqrt (b a)) :
    Tendsto
      (fun a => (Real.sqrt (b a) : ℂ) *
        ((∫ θ : ℝ in -Real.pi..-δ a, H a θ) +
          ∫ θ : ℝ in δ a..Real.pi, H a θ))
      l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hη : 0 < ε / (2 * Real.pi + 1) := by positivity
  filter_upwards [hb.eventually_gt_atTop 0, hδ, hH _ hη] with a hba hδa hHa
  have hsqrt : 0 < Real.sqrt (b a) := Real.sqrt_pos.2 hba
  have side : ∀ p q : ℝ, |q - p| ≤ Real.pi → (∀ θ ∈ uIoc p q, θ ≠ Real.pi →
      δ a ≤ |θ| ∧ |θ| < Real.pi) → ‖∫ θ : ℝ in p..q, H a θ‖ ≤
        ε / (2 * Real.pi + 1) / Real.sqrt (b a) * Real.pi := fun p q hpq h =>
    (intervalIntegral.norm_integral_le_of_norm_le_const_ae (by
      filter_upwards [volume.ae_ne Real.pi] with θ hne hθ using
        hHa θ (h θ hθ hne).1 (h θ hθ hne).2)).trans
      (mul_le_mul_of_nonneg_left hpq (by positivity))
  have hleft := side (-Real.pi) (-δ a) (by rw [abs_of_nonneg] <;> linarith) fun θ hθ _ => by
    rw [uIoc_of_le (by linarith)] at hθ
    rw [abs_of_nonpos (by linarith [hθ.2])]
    constructor <;> linarith [hθ.1, hθ.2]
  have hright := side (δ a) Real.pi (by rw [abs_of_nonneg] <;> linarith) fun θ hθ hne => by
    rw [uIoc_of_le hδa.2.le] at hθ
    rw [abs_of_nonneg (by linarith [hθ.1])]
    exact ⟨hθ.1.le, hθ.2.lt_of_ne hne⟩
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt.le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hleft hright))
    hsqrt.le).trans_lt ?_
  field_simp
  nlinarith

private theorem hayman_normalized_locality
    (P G0 : ℂ) (θ A B ε : ℝ) (n : ℕ)
    (hG : G0 ≠ 0) (hA : A = (n : ℝ))
    (hloc : ‖P - G0 * Complex.exp
      (Complex.I * (θ : ℂ) * (A : ℂ) - ((θ ^ 2 * B / 2 : ℝ) : ℂ))‖ ≤
      ε * ‖G0 * Complex.exp
        (Complex.I * (θ : ℂ) * (A : ℂ) - ((θ ^ 2 * B / 2 : ℝ) : ℂ))‖) :
    ‖P * Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) / G0 -
      (Real.exp (-(B / 2) * θ ^ 2) : ℂ)‖ ≤
      ε * Real.exp (-(B / 2) * θ ^ 2) := by
  subst hA
  rw [show -(B / 2) * θ ^ 2 = -(θ ^ 2 * B / 2) by ring]
  have hid : P * Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) / G0 -
      (Real.exp (-(θ ^ 2 * B / 2)) : ℂ) = (P - G0 * Complex.exp (Complex.I * (θ : ℂ) *
        ((n : ℝ) : ℂ) - ((θ ^ 2 * B / 2 : ℝ) : ℂ))) *
          Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) / G0 := by
    rw [sub_mul, mul_assoc G0, ← Complex.exp_add, sub_div, mul_div_cancel_left₀ _ hG,
      Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [hid, norm_div, norm_mul, hayman_norm_phase, mul_one, div_le_iff₀ (norm_pos_iff.2 hG)]
  refine hloc.trans_eq ?_
  rw [norm_mul, hayman_norm_model]
  ring

private theorem hayman_normalized_integral_tendsto
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (b δ : α → ℝ) (H : α → ℝ → ℂ)
    (hb : Tendsto b l atTop)
    (hδ : ∀ᶠ a in l, 0 ≤ δ a ∧ δ a < Real.pi)
    (hscale : Tendsto (fun a => δ a * Real.sqrt (b a)) l atTop)
    (hHcont : ∀ᶠ a in l, Continuous (H a))
    (hcentral : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ θ : ℝ, |θ| ≤ δ a →
      ‖H a θ - (Real.exp (-(b a / 2) * θ ^ 2) : ℂ)‖ ≤
        ε * Real.exp (-(b a / 2) * θ ^ 2))
    (htail : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ θ : ℝ,
      δ a ≤ |θ| → |θ| < Real.pi →
        ‖H a θ‖ ≤ ε / Real.sqrt (b a)) :
    Tendsto
      (fun a => (Real.sqrt (b a) : ℂ) *
        ∫ θ : ℝ in -Real.pi..Real.pi, H a θ)
      l (𝓝 (Real.sqrt (2 * Real.pi) : ℂ)) := by
  have h := ((hayman_gaussian_scaled_tendsto b δ hb hscale).ofReal.add
    (hayman_central_error_scaled_tendsto b δ
      (fun a θ => H a θ - (Real.exp (-(b a / 2) * θ ^ 2) : ℂ)) hb
      (hδ.mono fun _ ha => ha.1) hscale hcentral)).add
    (hayman_tail_scaled_tendsto b δ H hb hδ htail)
  rw [add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hHcont] with a hca
  have hg : Continuous (fun θ : ℝ => (Real.exp (-(b a / 2) * θ ^ 2) : ℂ)) := by fun_prop
  rw [intervalIntegral.integral_sub (hca.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_ofReal, ← intervalIntegral.integral_add_adjacent_intervals
      (hca.intervalIntegrable (-Real.pi) (-δ a)) (hca.intervalIntegrable _ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hca.intervalIntegrable (-δ a) (δ a)) (hca.intervalIntegrable _ Real.pi)]
  push_cast
  ring

private theorem hayman_coefficient_ratio_identity
    (r B : ℝ) (n : ℕ) (G0 J : ℂ)
    (hr : r ≠ 0) (hB : 0 < B) (hG : G0 ≠ 0) :
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (r : ℂ) ^ (-(n : ℤ)) * J) /
        (G0 / ((r : ℂ) ^ n * (Real.sqrt (2 * Real.pi * B) : ℂ))) =
      ((Real.sqrt B : ℂ) * (J / G0)) /
        (Real.sqrt (2 * Real.pi) : ℂ) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsqrtB : Real.sqrt B ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hB)
  rw [Real.sqrt_mul (mul_nonneg (by norm_num) Real.pi_pos.le)]
  push_cast
  rw [zpow_neg, zpow_natCast]
  field_simp
  have hsqrtpiC : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = (2 * Real.pi : ℝ) := by
    exact_mod_cast Real.sq_sqrt (mul_nonneg (by norm_num) Real.pi_pos.le)
  rw [hsqrtpiC]
  push_cast
  ring

/-- **Hayman's coefficient asymptotic (finite radius).** Let $G : \mathbb{C} \to \mathbb{C}$ be
Hayman admissible on $(R_0, \rho)$, with Hayman auxiliary functions $A$ and $B$. Let
$(c_n)_{n \ge 0}$ be complex numbers such that $\sum_{n \ge 0} c_n z^n$ converges absolutely to
$G(z)$ for every complex $z$ with $|z| < \rho$, and let $(r_n)_{n \ge 0}$ be real numbers such
that for all sufficiently large $n$, $r_n \in (R_0, \rho)$, $A(r_n) = n$, and $r_n$ is the only
$r \in (R_0, \rho)$ with $A(r) = n$. Then, as $n \to \infty$,
$$c_n \sim \frac{G(r_n)}{r_n^n \sqrt{2\pi B(r_n)}}.$$

Proof: The saddle converges to the finite radius, Cauchy's coefficient integral is split at the
admissibility cutoff, and the central Gaussian term and decaying tails are normalized separately.

Proves `Wanted` entry `hayman_coefficient_asymptotic`.

Source: arXiv:1906.07169v2, tex lines 495-506.
-/
theorem hayman_coefficient_asymptotic
    (G : ℂ → ℂ) (coeff : ℕ → ℂ) (R0 ρ : ℝ) (saddle : ℕ → ℝ) :
    IsHaymanAdmissible G R0 ρ →
    (∀ z : ℂ, ‖z‖ < ρ → HasSum (fun n => coeff n * z ^ n) (G z)) →
    (∀ᶠ n : ℕ in Filter.atTop, saddle n ∈ Set.Ioo R0 ρ ∧
      haymanAuxiliaryA G (saddle n) = (n : ℝ) ∧
      (∀ r ∈ Set.Ioo R0 ρ, haymanAuxiliaryA G r = (n : ℝ) → r = saddle n)) →
    Asymptotics.IsEquivalent Filter.atTop coeff
      (fun n => G (saddle n : ℂ) /
        ((saddle n : ℂ) ^ n *
          (Real.sqrt (2 * Real.pi * haymanAuxiliaryB G (saddle n)) : ℂ))) := by
  rintro ⟨hR0, hRρ, hG, haxis, hAinf, hBinf, δ, hδ, hloc, hdecay⟩ hsum hsaddle
  have hrs : Tendsto saddle atTop (𝓝[Ioo R0 ρ] ρ) := hayman_saddle_tendsto hRρ
    (hayman_auxiliaryA_continuousOn hR0 hG fun r hr => (haxis r hr).1) hAinf hsaddle
  have hBsat : Tendsto (fun n => haymanAuxiliaryB G (saddle n)) atTop atTop := hBinf.comp hrs
  have hev : ∀ᶠ n : ℕ in atTop, saddle n ∈ Ioo R0 ρ ∧ haymanAuxiliaryA G (saddle n) = (n : ℝ) ∧
      0 < saddle n ∧ G (saddle n : ℂ) ≠ 0 ∧ 0 < haymanAuxiliaryB G (saddle n) := by
    filter_upwards [hsaddle, hBsat.eventually_gt_atTop 0] with n hn hBn
    exact ⟨hn.1, hn.2.1, hR0.trans hn.1.1, fun h => by simpa [h] using (haxis _ hn.1).1, hBn⟩
  have hangular := hayman_normalized_integral_tendsto (fun n => haymanAuxiliaryB G (saddle n))
    (fun n => δ (saddle n)) (fun n θ => G ((saddle n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) / G (saddle n : ℂ)) hBsat
    ((hrs.eventually hδ).mono fun _ hn => ⟨hn.1.le, hn.2⟩)
    ((hayman_cutoff_scaled_tendsto (fun r hr => (haxis r hr).1) hBinf hδ hloc hdecay).comp hrs)
    (by
      filter_upwards [hev] with n hn
      refine ((hG.continuousOn.comp_continuous (by fun_prop) fun θ => ?_).mul
        (by fun_prop)).div_const _
      simpa [mem_ball, Complex.norm_exp, abs_of_pos hn.2.2.1] using hn.1.2)
    (fun ε hε => by
      filter_upwards [hev, hrs.eventually (hloc ε hε)] with n hn hl θ hθ
      exact hayman_normalized_locality _ _ θ _ _ ε n hn.2.2.2.1 hn.2.1 (hl θ hθ))
    (fun ε hε => by
      filter_upwards [hev, hrs.eventually (hdecay ε hε)] with n hn hd θ h1 h2
      rw [norm_div, norm_mul, hayman_norm_phase, mul_one, div_le_iff₀ (norm_pos_iff.2 hn.2.2.2.1)]
      exact (hd θ h1 h2).trans_eq (by ring))
  have hsqrtpi : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine (isEquivalent_iff_tendsto_one ?_).2 ?_
  · filter_upwards [hev] with n ⟨_, _, hrn, hGn, hBn⟩
    exact div_ne_zero hGn (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hrn.ne'))
      (Complex.ofReal_ne_zero.mpr (by positivity)))
  have hnormalized := hangular.div_const (Real.sqrt (2 * Real.pi) : ℂ)
  rw [div_self hsqrtpi] at hnormalized
  refine hnormalized.congr' ?_
  filter_upwards [hev] with n ⟨hI, _, hrn, hGn, hBn⟩
  rw [Pi.div_apply, hayman_powerSeries_coefficient_eq_intervalIntegral G coeff (hR0.trans hRρ)
    hrn hI.2 hsum n, intervalIntegral.integral_div]
  exact (hayman_coefficient_ratio_identity (saddle n) (haymanAuxiliaryB G (saddle n)) n
    (G (saddle n : ℂ)) _ hrn.ne' hBn hGn).symm

end MetaMathlibExt
