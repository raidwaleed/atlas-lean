/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

section
open MeasureTheory Complex Set Filter Metric
open scoped Topology

namespace MathlibExt.Analysis.Complex.FatouRadialWanted

/-!
# Fatou radial limit theorem for `H∞` on the disc
-/

/-- N1: bounded holomorphic on disc has Lipschitz primitive (Morera + extension). -/
private theorem exists_lipschitz_primitive_on_unit_disc
    (f : ℂ → ℂ) {M : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ∃ G : ℂ → ℂ, ∃ K : NNReal, LipschitzWith K G ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (f z)
        z := by
  obtain ⟨F, hF⟩ := hf.isExactOn_ball
  obtain ⟨G, hGlip, hGeq⟩ := ((convex_ball (0 : ℂ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx => (hF x hx).hasDerivWithinAt)
    fun x hx => NNReal.le_toNNReal_of_coe_le (hM x hx)).extend_finite_dimension
  exact ⟨G, _, hGlip, fun z hz => (hF z hz).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw => (hGeq hw).symm)⟩

/-- N2: boundary trace of a map Lipschitz on the unit circle is a.e. differentiable
(1-D Rademacher). -/
private theorem ae_differentiableAt_circle_comp {K : NNReal} {G : ℂ → ℂ}
    (hG : LipschitzOnWith K G (Metric.sphere (0 : ℂ) 1)) :
    ∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun t : ℝ => G (Complex.exp ((t : ℂ) * Complex.I))) θ := by
  have he : (fun t : ℝ => G (Complex.exp ((t : ℂ) * Complex.I))) = G ∘ (circleMap 0 1) := by
    funext t
    simp [circleMap_zero]
  rw [he]
  have hc : LipschitzOnWith (K * Real.nnabs 1) (G ∘ circleMap 0 1) univ :=
    hG.comp (lipschitzWith_circleMap 0 1).lipschitzOnWith
      (fun t _ => circleMap_mem_sphere 0 zero_le_one t)
  exact (lipschitzOnWith_univ.mp hc).ae_differentiableAt_real

/-- N8: Lorentzian mass bound on [-π, π]. -/
private theorem integral_lorentzian_le_pi {a : ℝ} :
    ∫ t in (-Real.pi)..Real.pi, a / (a ^ 2 + t ^ 2) ≤ Real.pi := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.pi_pos.le]
  have hderiv (x : ℝ) : HasDerivAt (fun t => Real.arctan (t / a)) (a / (a ^ 2 + x ^ 2)) x :=
    ((hasDerivAt_id' x).div_const a).arctan.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (Continuous.intervalIntegrable (by fun_prop (disch := intro t; positivity)) _ _)]
  linarith [Real.arctan_lt_pi_div_two (Real.pi / a),
    Real.neg_pi_div_two_lt_arctan ((-Real.pi) / a), Real.pi_pos]

/-- N7a: quadratic lower bound for Poisson denominator. -/
private theorem fatou_kernel_denom_bound {r t : ℝ} (hr1 : 1 / 2 ≤ r)
    (ht : |t| ≤ Real.pi) :
    1 - 2 * r * Real.cos t + r ^ 2 ≥ (2 / Real.pi ^ 2) * ((1 - r) ^ 2 + t ^ 2) := by
  have hcos : Real.cos t ≤ 1 - 2 / Real.pi ^ 2 * t ^ 2 := Real.cos_le_one_sub_mul_cos_sq ht
  have hk : 2 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hk0 : 0 ≤ 2 / Real.pi ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (1 - r)),
    mul_nonneg (by linarith : 0 ≤ 2 * r - 1) (mul_nonneg hk0 (sq_nonneg t)),
    mul_nonneg (by linarith : 0 ≤ 2 * r) (sub_nonneg.mpr hcos)]

private theorem rat_ident {u r : ℂ} (hr : r ≠ 0) (h1 : u - r ≠ 0) (h2 : u - r⁻¹ ≠ 0) :
    u * (((u - r) ^ 2)⁻¹ - (r ^ 2)⁻¹ * ((u - r⁻¹) ^ 2)⁻¹)
      = (r ^ 2 - 1) * (u - u⁻¹) / ((u - r) * (u⁻¹ - r)) ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have h3 : u * r - 1 ≠ 0 := fun h => h2 (by field_simp; linear_combination h)
  have h4 : 1 - u * r ≠ 0 := fun h => h3 (by linear_combination -h)
  rw [show u - r⁻¹ = (u * r - 1) / r by field_simp, show u⁻¹ - r = (1 - u * r) / u by field_simp]
  field_simp
  ring

private theorem exp_sub_inv {t : ℝ} :
    Complex.exp ((t : ℂ) * Complex.I) - (Complex.exp ((t : ℂ) * Complex.I))⁻¹
      = 2 * Complex.I * Complex.sin ((t : ℂ)) := by
  rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg]
  ring

private theorem exp_prod_eq {t : ℝ} {r : ℝ} :
    (Complex.exp ((t : ℂ) * Complex.I) - (r : ℂ))
      * ((Complex.exp ((t : ℂ) * Complex.I))⁻¹ - (r : ℂ))
      = ((1 - 2 * r * Real.cos t + r ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg]
  push_cast
  linear_combination Complex.sin_sq_add_cos_sq t - Complex.sin t ^ 2 * Complex.I_sq

/-- For `0 < r < 1` and `‖z‖ ≤ 1`, `z - r⁻¹ ≠ 0`, since `r⁻¹` lies outside the closed unit
disc. -/
private theorem sub_ofReal_inv_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : z - (r : ℂ)⁻¹ ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h, norm_inv, Complex.norm_of_nonneg hr0.le] at hz
  have hrinv : (1 : ℝ) < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  linarith

private theorem fatou_kernel_identity {r t : ℝ} (hr : r ≠ 0) :
    (Complex.exp ((t : ℂ) * Complex.I)) *
      ((Complex.exp ((t : ℂ) * Complex.I) - (r : ℂ)) ^ (-2 : ℤ)
        - ((r : ℂ) ^ 2)⁻¹ * (Complex.exp ((t : ℂ) * Complex.I) - (r : ℂ)⁻¹) ^ (-2 : ℤ))
      = -2 * Complex.I * (((1 - r ^ 2) * Real.sin t / (1 - 2 * r * Real.cos t + r ^ 2) ^ 2 : ℝ) :
          ℂ) := by
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  by_cases habs : |r| = 1
  · have hr2 : r ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
    have hr2c : (r : ℂ) ^ 2 = 1 := by exact_mod_cast hr2
    have hrinv : (r : ℂ)⁻¹ = r := inv_eq_of_mul_eq_one_right (by rw [← sq, hr2c])
    rw [hrinv, hr2c, inv_one, one_mul, sub_self, mul_zero]
    simp [hr2]
  have hur : Complex.exp ((t : ℂ) * Complex.I) - (r : ℂ) ≠ 0 := by
    intro h
    have h1 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = ‖(r : ℂ)‖ := by rw [sub_eq_zero.mp h]
    rw [hnorm, Complex.norm_real, Real.norm_eq_abs] at h1
    exact habs h1.symm
  have hurinv : Complex.exp ((t : ℂ) * Complex.I) - (r : ℂ)⁻¹ ≠ 0 := by
    intro h
    have h1 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = ‖(r : ℂ)⁻¹‖ := by rw [sub_eq_zero.mp h]
    rw [hnorm, norm_inv, Complex.norm_real, Real.norm_eq_abs] at h1
    exact habs (by rw [← inv_inv |r|, ← h1, inv_one])
  rw [zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
  have hrat := rat_ident hr0' hur hurinv
  rw [hrat, exp_sub_inv, exp_prod_eq, ← Complex.ofReal_sin]
  push_cast
  ring
private theorem circleIntegral_sub_sq_eq_deriv_unit_disc
    {G g : ℂ → ℂ} (hGcont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    (hG : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (g z) z)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (∮ z in C((0 : ℂ), 1), (z - w) ^ (-2 : ℤ) • G z)
      = (2 * (Real.pi : ℂ) * Complex.I) * g w := by
  have hDiff : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) 1) :=
    ⟨fun z hz => (hG z hz).differentiableAt.differentiableWithinAt,
      by rwa [closure_ball _ one_ne_zero]⟩
  have hderiv : HasDerivAt (fun w' => ∮ z in C((0 : ℂ), 1), (z - w')⁻¹ • G z)
      ((2 * (Real.pi : ℂ) * Complex.I) • g w) w :=
    ((hG w hw).const_smul _).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (isOpen_ball.mem_nhds hw) fun w' hw' => hDiff.circleIntegral_sub_inv_smul hw')
  exact (hderiv.unique (hasDerivAt_circleIntegral_sub_inv_smul
    ((hGcont.mono sphere_subset_closedBall).circleIntegrable zero_le_one)
    (by simpa using (mem_ball_zero_iff.mp hw).ne))).symm
private theorem circleIntegral_reflected_pole_eq_zero
    {G : ℂ → ℂ} (hGcont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    (hGdiff : ∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ G z)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∮ z in C((0 : ℂ), 1), (z - (r : ℂ)⁻¹) ^ (-2 : ℤ) • G z) = 0 := by
  have hsmul : (fun z : ℂ => (z - (r : ℂ)⁻¹) ^ (-2 : ℤ) • G z)
      = (fun z : ℂ => (z - (r : ℂ)⁻¹) ^ (-2 : ℤ) * G z) := by
    funext z; exact smul_eq_mul _ _
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable
    (by norm_num : (0 : ℝ) ≤ 1) (s := ∅) countable_empty ?_ ?_
  · exact ((continuousOn_id.sub continuousOn_const).zpow₀ (-2) fun z hz =>
      Or.inl (sub_ofReal_inv_ne_zero hr0 hr1 (mem_closedBall_zero_iff.mp hz))).smul
        hGcont
  · intro z hz
    have hzmem : z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa using hz.1
    have hzne : z - (r : ℂ)⁻¹ ≠ 0 :=
      sub_ofReal_inv_ne_zero hr0 hr1 (mem_ball_zero_iff.mp hzmem).le
    have hpow : DifferentiableAt ℂ (fun w : ℂ => (w - (r : ℂ)⁻¹) ^ (-2 : ℤ)) z :=
      (differentiableAt_id.sub_const _).zpow (Or.inl hzne)
    rw [hsmul]
    exact hpow.mul (hGdiff z hzmem)
private noncomputable def fatouKernel (r t : ℝ) : ℝ :=
  (1 - r ^ 2) * Real.sin t / (1 - 2 * r * Real.cos t + r ^ 2) ^ 2

private theorem deriv_eq_poisson_core
    {G g : ℂ → ℂ} (hGcont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    (hG : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (g z) z)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * (Real.pi : ℂ) * Complex.I * g ((r : ℂ))
      = 2 * ∫ t in (0 : ℝ)..2 * Real.pi,
        ((fatouKernel r t : ℂ) * G (Complex.exp ((t : ℂ) * Complex.I))) := by
  have hc : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [abs_of_pos hr0] using hr1
  have hGi : CircleIntegrable G 0 1 :=
    (hGcont.mono sphere_subset_closedBall).circleIntegrable zero_le_one
  have hF1i : CircleIntegrable (fun z : ℂ => (z - (r : ℂ)) ^ (-2 : ℤ) • G z) 0 1 := by
    refine hGi.sub_zpow_smul (-2) ?_
    rw [abs_one]
    exact fun h => sphere_disjoint_ball.ne_of_mem h hc rfl
  have haF2i : CircleIntegrable
      (fun z : ℂ => ((r : ℂ) ^ 2)⁻¹ • ((z - (r : ℂ)⁻¹) ^ (-2 : ℤ) • G z)) 0 1 := by
    refine (hGi.sub_zpow_smul (-2) ?_).const_smul (a := ((r : ℂ) ^ 2)⁻¹)
    rw [abs_one]
    exact fun h => sub_ofReal_inv_ne_zero hr0 hr1 (mem_sphere_zero_iff_norm.mp h).le (sub_self _)
  have hcomb := circleIntegral.integral_sub hF1i haF2i
  rw [circleIntegral.integral_smul, circleIntegral_reflected_pole_eq_zero hGcont
    (fun z hz => (hG z hz).differentiableAt) hr0 hr1, smul_zero, sub_zero,
    circleIntegral_sub_sq_eq_deriv_unit_disc hGcont hG hc] at hcomb
  rw [← hcomb, ← intervalIntegral.integral_const_mul]
  unfold circleIntegral
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hN3 := fatou_kernel_identity (t := θ) hr0.ne'
  simp only [deriv_circleMap, circleMap_zero, Complex.ofReal_one, one_mul, smul_eq_mul]
  change _ = -2 * Complex.I * (fatouKernel r θ : ℂ) at hN3
  linear_combination (G (Complex.exp (↑θ * Complex.I)) * Complex.I) * hN3
    + (-2 * (fatouKernel r θ : ℂ) * G (Complex.exp (↑θ * Complex.I))) * Complex.I_mul_I
private theorem kernel_shift {G : ℂ → ℂ} (r : ℝ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, (fatouKernel r t : ℂ)
      * G (Complex.exp ((t : ℂ) * Complex.I)))
    = ∫ t in (-Real.pi)..Real.pi, (fatouKernel r t : ℂ)
      * G (Complex.exp ((t : ℂ) * Complex.I)) := by
  have hper : Function.Periodic (fun t : ℝ => (fatouKernel r t : ℂ)
      * G (Complex.exp ((t : ℂ) * Complex.I))) (2 * Real.pi) := fun x => by
    have he : Complex.exp (((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I)
        = Complex.exp ((x : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [fatouKernel, Real.sin_add_two_pi, Real.cos_add_two_pi, he]
  have e := hper.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
  rwa [zero_add, show (-Real.pi) + 2 * Real.pi = Real.pi by ring] at e
private theorem poisson_div_algebra {g J : ℂ}
    (h2J : 2 * (Real.pi : ℂ) * Complex.I * g = 2 * J) :
    g = -(Complex.I / (Real.pi : ℂ)) * J := by
  field_simp
  linear_combination (-Complex.I / 2) * h2J + g * Real.pi * Complex.I_sq

private theorem deriv_eq_poisson_deriv_integral
    {G g : ℂ → ℂ} (hGcont : ContinuousOn G (Metric.closedBall (0 : ℂ) 1))
    (hG : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (g z) z)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    g ((r : ℂ)) = -(Complex.I / (Real.pi : ℂ)) * ∫ t in (-Real.pi)..Real.pi,
      ((fatouKernel r t : ℂ) * G (Complex.exp ((t : ℂ) * Complex.I))) := by
  have hcore := deriv_eq_poisson_core hGcont hG hr0 hr1
  rw [kernel_shift] at hcore
  exact poisson_div_algebra hcore
private theorem fatou_kernel_weighted_bound {r t : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 1)
    (ht : |t| ≤ Real.pi) :
    |t| * |fatouKernel r t|
      ≤ (Real.pi ^ 4 / 2) * ((1 - r) / ((1 - r) ^ 2 + t ^ 2)) := by
  rcases hr2.lt_or_eq with hr2 | rfl
  swap
  · simp [fatouKernel]
  have hDlo := fatou_kernel_denom_bound hr1 ht
  have hc : 0 < 2 / Real.pi ^ 2 * ((1 - r) ^ 2 + t ^ 2) := by positivity
  have hD : 0 < 1 - 2 * r * Real.cos t + r ^ 2 := by linarith
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have htsin : |t| * |Real.sin t| ≤ t ^ 2 := by
    rw [← sq_abs t, pow_two]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg t)
  calc |t| * |fatouKernel r t|
      = (1 - r ^ 2) * (|t| * |Real.sin t|) / (1 - 2 * r * Real.cos t + r ^ 2) ^ 2 := by
        rw [fatouKernel, abs_div, abs_mul, abs_pow, abs_of_nonneg h1r2, abs_of_pos hD]
        ring
    _ ≤ (2 * (1 - r)) * ((1 - r) ^ 2 + t ^ 2) /
          (2 / Real.pi ^ 2 * ((1 - r) ^ 2 + t ^ 2)) ^ 2 := by
        gcongr
        · nlinarith
        · linarith [sq_nonneg (1 - r)]
    _ = _ := by field_simp
private theorem poisson_deriv_integral_tendsto_zero {ψ : ℝ → ℂ}
    {K : ℝ} (hK : ∀ t : ℝ, ‖ψ t‖ ≤ K * |t|) (hψ : HasDerivAt ψ 0 0) :
    Filter.Tendsto (fun r : ℝ => ∫ t in (-Real.pi)..Real.pi,
      ((fatouKernel r t : ℂ) * ψ t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hψ0 : ψ 0 = 0 := norm_le_zero_iff.mp ((hK 0).trans_eq (by simp))
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  set C := Real.pi ^ 4 / 2 with hC
  have hCpos : 0 < C := by positivity
  set ε := ε₀ / (2 * (C * Real.pi + 1)) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨δ, hδ, hδψ⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp hψ).def hεpos)
  have hsmall : ∀ᶠ r in 𝓝[<] (1 : ℝ), |K| * C * ((1 - r) / δ ^ 2) * (2 * Real.pi) < ε := by
    have h : Filter.Tendsto (fun r : ℝ => |K| * C * ((1 - r) / δ ^ 2) * (2 * Real.pi)) (𝓝 1)
        (𝓝 (|K| * C * ((1 - 1) / δ ^ 2) * (2 * Real.pi))) := Continuous.tendsto (by fun_prop) 1
    exact (h.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using hεpos)
  filter_upwards [hsmall, Ico_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr hr1
  have ha : 0 < 1 - r := sub_pos.mpr hr1.2
  have hpt : ∀ t ∈ Ioc (-Real.pi) Real.pi, ‖(fatouKernel r t : ℂ) * ψ t‖ ≤
      ε * C * ((1 - r) / ((1 - r) ^ 2 + t ^ 2)) + |K| * C * ((1 - r) / δ ^ 2) := by
    intro t ht
    have hw := fatou_kernel_weighted_bound hr1.1 hr1.2.le (abs_le.mpr ⟨ht.1.le, ht.2⟩)
    rw [← hC] at hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases lt_or_ge |t| δ with h | h
    · have h1 : ‖ψ t‖ ≤ ε * |t| := by simpa [hψ0] using hδψ (y := t) (by simpa using h)
      have h2 : 0 ≤ |K| * C * ((1 - r) / δ ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (fatouKernel r t)),
        mul_le_mul_of_nonneg_left hw hεpos.le]
    · have h1 : ‖ψ t‖ ≤ |K| * |t| := (hK t).trans (by gcongr; exact le_abs_self K)
      have h2 : (1 - r) / ((1 - r) ^ 2 + t ^ 2) ≤ (1 - r) / δ ^ 2 := by
        gcongr
        rw [← sq_abs t]
        nlinarith [sq_nonneg (1 - r)]
      have h3 : 0 ≤ ε * C * ((1 - r) / ((1 - r) ^ 2 + t ^ 2)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (fatouKernel r t)),
        mul_le_mul_of_nonneg_left hw (abs_nonneg K),
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg K) hCpos.le)]
  have hint : IntervalIntegrable (fun t : ℝ => ε * C * ((1 - r) / ((1 - r) ^ 2 + t ^ 2))) volume
      (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop (disch := intro t; positivity)) _ _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
    (Filter.Eventually.of_forall hpt) (hint.add intervalIntegrable_const)
  rw [intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnorm
  have hlor := mul_le_mul_of_nonneg_left (integral_lorentzian_le_pi (a := 1 - r))
    (by positivity : 0 ≤ ε * C)
  have hεeq : ε * C * Real.pi + ε = ε₀ / 2 := by rw [hε]; field_simp
  rw [dist_zero_right]
  linarith
private theorem radial_limit_at_one_of_hasDerivAt_boundary
    {G : ℂ → ℂ} {K : NNReal} (hGlip : LipschitzWith K G)
    {g : ℂ → ℂ} (hG : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (g z) z)
    {c : ℂ}
    (hφ : HasDerivAt (fun t : ℝ => G (Complex.exp ((t : ℂ) * Complex.I))) c 0) :
    Filter.Tendsto (fun r : ℝ => g ((r : ℂ))) (𝓝[<] (1 : ℝ)) (𝓝 (c / Complex.I)) := by
  set L := c / Complex.I with hL
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
  -- `A` is `G` minus an affine map; `t ↦ A (exp (t * I))` has value and derivative `0` at `0`.
  let A : ℂ → ℂ := fun z => G z - G 1 - L * (z - 1)
  have hAcont : Continuous A := by
    have := hGlip.continuous
    fun_prop
  have hA : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt A (g z - L) z := fun z hz =>
    (((hG z hz).sub_const (G 1)).sub
      (((hasDerivAt_id z).sub_const 1).const_mul L)).congr_deriv (by rw [mul_one])
  have hψ : HasDerivAt (fun t : ℝ => A (Complex.exp ((t : ℂ) * Complex.I))) 0 0 := by
    convert (hφ.sub_const (G 1)).sub ((he.sub_const 1).const_mul L) using 1
    rw [hL, div_mul_cancel₀ c Complex.I_ne_zero, sub_self]
  have hK (t : ℝ) : ‖A (Complex.exp ((t : ℂ) * Complex.I))‖ ≤ (K + ‖L‖) * |t| := by
    have he1 : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
      rw [mul_comm, ← Real.norm_eq_abs]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have h1 := hGlip.dist_le_mul (Complex.exp ((t : ℂ) * Complex.I)) 1
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : ‖A (Complex.exp ((t : ℂ) * Complex.I))‖ ≤ _ :=
      norm_sub_le _ (L * (Complex.exp ((t : ℂ) * Complex.I) - 1))
    rw [norm_mul] at h2
    nlinarith [mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ (K : ℝ) + ‖L‖)]
  have hlim := (poisson_deriv_integral_tendsto_zero hK hψ).const_mul
    (-(Complex.I / (Real.pi : ℂ)))
  rw [mul_zero] at hlim
  rw [← tendsto_sub_nhds_zero_iff]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact (deriv_eq_poisson_deriv_integral hAcont.continuousOn hA hr.1 hr.2).symm
private theorem rotate_lipschitz_primitive
    {G f : ℂ → ℂ} {K : NNReal} (hG : LipschitzWith K G)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (f z) z)
    {θ : ℝ} {ω : ℂ} (hω : ω = Complex.exp ((θ : ℂ) * Complex.I)) :
    (LipschitzWith K (fun z => G (ω * z)))
    ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt (fun z => G (ω * z)) (ω * f (ω * z)) z)
    ∧ (DifferentiableAt ℝ (fun (t : ℝ) => G (Complex.exp ((t : ℂ) * Complex.I))) θ →
        HasDerivAt (fun t : ℝ => G (ω * Complex.exp ((t : ℂ) * Complex.I)))
          (deriv (fun (t : ℝ) => G (Complex.exp ((t : ℂ) * Complex.I))) θ) 0) := by
  have hω1 : ‖ω‖ = 1 := by
    rw [hω]
    exact Complex.norm_exp_ofReal_mul_I θ
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, fun z hz => ?_, fun hφ => ?_⟩
  · refine (hG.dist_le_mul _ _).trans_eq ?_
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hω1, one_mul]
  · have hmem : ω * z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [hω1] using hz
    exact ((hf _ hmem).comp z ((hasDerivAt_id z).const_mul ω)).congr_deriv
      (by rw [mul_one, mul_comm])
  · have hder := HasDerivAt.comp_const_add θ 0 (by rw [add_zero]; exact hφ.hasDerivAt)
    convert hder using 2 with t
    rw [hω, ← Complex.exp_add]
    push_cast
    ring_nf
/--
**Fatou's theorem on radial limits.** Let $f : \mathbb{C} \to \mathbb{C}$ be holomorphic and
bounded on the open unit disc $|z| < 1$. Then for Lebesgue-almost every $\theta \in [0, 2\pi]$ the
radial limit $\lim_{r \to 1^-} f(r e^{i\theta})$ exists in $\mathbb{C}$.

Source: Fatou radial limit theorem for H∞, P. Fatou, Acta Math. 30
(1906); see Rudin, Real and Complex Analysis, Bounded Analytic Functions; Lean is bounded
holomorphic on ball 0 1 with a.e. radial limit via volume.restrict Icc 0 (2π) and 𝓝[<] 1.

Proves `Wanted` entry `fatou_radial_limit`.
-/
theorem fatou_radial_limit
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_bdd : ∃ M : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ∀ᵐ θ : ℝ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      ∃ L : ℂ,
        Filter.Tendsto (fun r : ℝ =>
          f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  obtain ⟨M, hM⟩ := hf_bdd
  obtain ⟨G, K, hGlip, hG⟩ := exists_lipschitz_primitive_on_unit_disc f hf_diff hM
  have hae := ae_differentiableAt_circle_comp hGlip.lipschitzOnWith
  have hrest : ∀ᵐ θ : ℝ ∂(volume.restrict (Icc (0 : ℝ) (2 * Real.pi))),
      DifferentiableAt ℝ (fun t : ℝ => G (Complex.exp ((t : ℂ) * Complex.I))) θ :=
    ae_restrict_of_ae hae
  filter_upwards [hrest] with θ hθ
  set ω := Complex.exp ((θ : ℂ) * Complex.I) with hωdef
  have hω : ω = Complex.exp ((θ : ℂ) * Complex.I) := rfl
  have hω0 : ω ≠ 0 := by rw [hω]; exact Complex.exp_ne_zero _
  obtain ⟨hGθlip, hGθ, hGθφ⟩ := rotate_lipschitz_primitive hGlip hG hω
  have hder := hGθφ hθ
  have hlim := radial_limit_at_one_of_hasDerivAt_boundary hGθlip hGθ hder
  refine ⟨ω⁻¹ * (deriv (fun (t : ℝ) =>
    G (Complex.exp ((t : ℂ) * Complex.I))) θ / Complex.I), ?_⟩
  have hmul := hlim.const_mul (ω⁻¹)
  apply Filter.Tendsto.congr _ hmul
  intro r
  change ω⁻¹ * ((fun z : ℂ => ω * f (ω * z)) ((r : ℂ))) = f ((r : ℂ) * ω)
  change ω⁻¹ * (ω * f (ω * ((r : ℂ)))) = f ((r : ℂ) * ω)
  rw [← mul_assoc, inv_mul_cancel₀ hω0, one_mul, mul_comm ω ((r : ℂ))]

end MathlibExt.Analysis.Complex.FatouRadialWanted
end
