/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Analysis.LaplaceTransform.ExponentialBound
import MathlibExt.Analysis.PerronKernel
public import MathlibExt.Analysis.LaplaceTransform.Basic

/-!
# Newman's Tauberian theorem

Newman's analytic (Tauberian) theorem for a bounded measurable function whose Laplace
transform extends analytically to the closed right half-plane. Following D. J. Newman,
"Simple analytic proof of the prime number theorem", Amer. Math. Monthly 87 (1980)
693–696, in the form of D. Zagier, "Newman's short proof of the prime number theorem",
Amer. Math. Monthly 104 (1997) 705–708.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

/-- Newman kernel `k_R(z) = (1 + z^2 / R^2) / z`. At `z = 0` this is junk (0). -/
private noncomputable def newman_kernel (R : ℝ) (z : ℂ) : ℂ :=
  (1 + z ^ 2 / (R : ℂ) ^ 2) / z

/-- Partial Laplace transform `g_T(z) = ∫ t in 0..T, exp(-z t) * f t`. -/
private noncomputable def newman_partial (f : ℝ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)) * f t

/-- Newman's integrand `H z * exp (z * T) * k_R z` for a function `H`. -/
private noncomputable def newman_F (H : ℂ → ℂ) (T R : ℝ) (z : ℂ) : ℂ :=
  H z * Complex.exp (z * (T : ℂ)) * newman_kernel R z

/-- Integral of `Φ` along three sides of a rectangle: the integral along `Im z = -R` from `Re z = p`
to `Re z = q`, minus the one along `Im z = R`, plus `ε` times the integral of `Φ (c + y * I)` over
`y` from `-R` to `R`. For `0 < δ` and `0 < R`, the contour around `[-δ, R] × [-R, R]` is cut at
`Re z = 0` into its right part `newman_J Φ R 0 R R I` and its left part
`newman_J Φ R (-δ) 0 (-δ) (-I)`. -/
private noncomputable def newman_J (Φ : ℂ → ℂ) (R p q c : ℝ) (ε : ℂ) : ℂ :=
  (∫ x : ℝ in p..q, Φ (x + ((-R : ℝ) : ℂ) * Complex.I)) - (∫ x : ℝ in p..q, Φ (x + R * Complex.I))
    + ε * ∫ y : ℝ in (-R)..R, Φ (c + y * Complex.I)

/-- `x + s * I ≠ 0` for real `x` and `s` with `s ≠ 0`. -/
private lemma newman_hor_ne {s : ℝ} (hs : s ≠ 0) (x : ℝ) : (x : ℂ) + s * Complex.I ≠ 0 :=
  fun h => hs (by simpa using congrArg Complex.im h)

/-- `c + y * I ≠ 0` for real `c` and `y` with `c ≠ 0`. -/
private lemma newman_ver_ne {c : ℝ} (hc : c ≠ 0) (y : ℝ) : (c : ℂ) + y * Complex.I ≠ 0 :=
  fun h => hc (by simpa using congrArg Complex.re h)

/-- Kernel bound on horizontal sides: `‖k_R(x + s * I)‖ ≤ 2 * |x| / R ^ 2` if `0 < R` and
`|s| = R`. -/
private lemma newman_kernel_norm_horizontal {R s : ℝ} (hR : 0 < R) (hs : |s| = R) (x : ℝ) :
    ‖newman_kernel R (x + s * Complex.I)‖ ≤ 2 * |x| / R ^ 2 := by
  have hz0 := newman_hor_ne (abs_pos.1 (hs ▸ hR)) x
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hs2 : (s : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    rw [← hs]
    exact_mod_cast (sq_abs s).symm
  -- Since `s ^ 2 = R ^ 2`, the numerator factors: `R ^ 2 + z ^ 2 = x * (z + s * I)`.
  have key : newman_kernel R (x + s * Complex.I) =
      x * (x + s * Complex.I + s * Complex.I) / (R ^ 2 * (x + s * Complex.I)) := by
    unfold newman_kernel
    field_simp
    linear_combination (s : ℂ) ^ 2 * Complex.I_sq - hs2
  have hle : ‖(x : ℂ) + s * Complex.I + s * Complex.I‖ ≤ 2 * ‖(x : ℂ) + s * Complex.I‖ := by
    have h : ‖(s : ℂ) * Complex.I‖ ≤ ‖(x : ℂ) + s * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm (x + s * Complex.I)
    linarith [norm_add_le ((x : ℂ) + s * Complex.I) (s * Complex.I)]
  rw [key, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination |x| * R ^ 2 * hle

/-- Kernel bound on vertical sides: `‖k_R(c + y * I)‖ ≤ 3 / |c|` if `0 < |c| ≤ R` and
`|y| ≤ R`. -/
private lemma newman_kernel_norm_vertical {R c y : ℝ} (hc : c ≠ 0) (hcR : |c| ≤ R) (hy : |y| ≤ R) :
    ‖newman_kernel R (c + y * Complex.I)‖ ≤ 3 / |c| := by
  have hc' := abs_pos.2 hc
  have hR := hc'.trans_le hcR
  have hz0 := newman_ver_ne hc y
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hlo : |c| ≤ ‖(c : ℂ) + y * Complex.I‖ := by
    simpa using Complex.abs_re_le_norm (c + y * Complex.I)
  have hhi : ‖(c : ℂ) + y * Complex.I‖ ≤ 2 * R := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simpa [two_mul] using add_le_add hcR hy
  have key : newman_kernel R (c + y * Complex.I) =
      1 / (c + y * Complex.I) + (c + y * Complex.I) / R ^ 2 := by
    unfold newman_kernel
    field_simp
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  calc 1 / ‖(c : ℂ) + y * Complex.I‖ + ‖(c : ℂ) + y * Complex.I‖ / R ^ 2
      ≤ 1 / |c| + 2 * R / R ^ 2 := by gcongr
    _ = 1 / |c| + 2 / R := by field_simp
    _ ≤ 1 / |c| + 2 / |c| := by gcongr
    _ = 3 / |c| := by ring

/-- The partial transform `g_T` is entire for `0 ≤ T` if `f` is almost everywhere strongly
measurable on `(0, ∞)` and `‖f t‖ ≤ B` for `t ≥ 0`, where `0 ≤ B`. -/
private lemma newman_partial_differentiable {f : ℝ → ℂ} {B : ℝ}
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (newman_partial f T) := by
  -- It is the Laplace transform of the truncation of `f` to `(0, T]`.
  have heq : laplace (indicator (Ioc 0 T) f) = newman_partial f T := by
    funext z
    unfold laplace newman_partial
    rw [intervalIntegral.integral_of_le hT]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun t ht => by simp [ht.2]).trans
        (setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [ht])
  rw [← heq]
  intro z
  refine (differentiableOn_laplace_of_norm_le_exp _ (z.re - 1) (B * Real.exp (|z.re - 1| * T))
    (hfmeas.indicator measurableSet_Ioc) (by positivity) fun t ht => ?_).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (sub_one_lt z.re))
  by_cases hmem : t ∈ Ioc 0 T
  · rw [indicator_of_mem hmem, mul_assoc, ← Real.exp_add]
    refine (hbound t ht).trans (le_mul_of_one_le_right hB (Real.one_le_exp ?_))
    nlinarith [neg_abs_le (z.re - 1), abs_nonneg (z.re - 1), hmem.1, hmem.2]
  · rw [indicator_of_notMem hmem, norm_zero]
    positivity

/-- `‖exp (-z * t) * f t‖ ≤ B * exp (-Re z * t)` for `t ≥ 0`, if `‖f t‖ ≤ B` for `t ≥ 0`. -/
private lemma newman_integrand_le {f : ℝ → ℂ} {B : ℝ} (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-z * (t : ℂ)) * f t‖ ≤ B * Real.exp (-z.re * t) := by
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.exp_nonneg _)

/-- Tail bound `‖(G z - g_T z) * exp (z * T)‖ ≤ B / Re z` for `Re z > 0` and `0 ≤ T`, if
`‖f t‖ ≤ B` for `t ≥ 0` and `f` has Laplace transform `G s` at every `s` with `Re s > 0`. -/
private lemma newman_tail_bound {f : ℝ → ℂ} {B : ℝ} (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    {G : ℂ → ℂ} (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(G z - newman_partial f T z) * Complex.exp (z * (T : ℂ))‖ ≤ B / z.re := by
  obtain ⟨hconv, hval⟩ := hG z hz
  have hneg : -z.re < 0 := neg_neg_iff_pos.2 hz
  have htail : G z - newman_partial f T z = ∫ t : ℝ in Ioi T, Complex.exp (-z * (t : ℂ)) * f t := by
    rw [← hval, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_interval_add_Ioi hconv
      (hconv.mono_set (Ioi_subset_Ioi hT))).symm
  have hle := norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi hneg T).const_mul B)
    ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun t ht => newman_integrand_le hbound z (hT.trans (le_of_lt ht))))
  rw [integral_const_mul, integral_exp_mul_Ioi hneg T, neg_mul, Real.exp_neg] at hle
  rw [htail, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
  refine (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans_eq ?_
  field_simp

/-- Partial bound `‖g_T z * exp (z * T)‖ ≤ B / (-Re z)` for `Re z < 0` and `0 ≤ T`, if `0 ≤ B` and
`‖f t‖ ≤ B` for `t ≥ 0`. -/
private lemma newman_partial_bound_left {f : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖newman_partial f T z * Complex.exp (z * (T : ℂ))‖ ≤ B / -z.re := by
  have hneg : 0 < -z.re := neg_pos.2 hz
  have hle : ‖newman_partial f T z‖ ≤ ∫ t : ℝ in (0 : ℝ)..T, B * Real.exp (-z.re * t) :=
    intervalIntegral.norm_integral_le_of_norm_le hT
      (ae_of_all _ fun t ht => newman_integrand_le hbound z ht.1.le)
      (Continuous.intervalIntegrable (by fun_prop) 0 T)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hneg.ne',
    mul_zero, integral_exp, Real.exp_zero, smul_eq_mul, neg_mul, Real.exp_neg] at hle
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
  calc ‖newman_partial f T z‖ * Real.exp (z.re * T)
      ≤ B * ((-z.re)⁻¹ * ((Real.exp (z.re * T))⁻¹ - 1)) * Real.exp (z.re * T) := by gcongr
    _ = B / -z.re * (1 - Real.exp (z.re * T)) := by field_simp
    _ ≤ B / -z.re := mul_le_of_le_one_right (by positivity) (sub_le_self 1 (Real.exp_nonneg _))

/-- If `G` is analytic at every point of `Re s ≥ 0` and `0 < R`, then for some `0 < δ < R` it is
analytic at every point of `[-δ, R] × [-R, R]`, by compactness of `[-R, R]`. -/
private lemma newman_exists_delta {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G {s | 0 ≤ s.re})
    {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
      ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → AnalyticAt ℂ G z := by
  have hc : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I := by fun_prop
  have h : ∀ᶠ x : ℝ in 𝓝 0, ∀ y ∈ Icc (-R) R, AnalyticAt ℂ G (x + y * Complex.I) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun y _ =>
      hc.continuousAt.eventually (hG _ (by simp)).eventually_analyticAt
  obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min (ε / 2) (R / 2), by positivity, (min_le_right _ _).trans_lt (half_lt_self hR),
    fun z hz _ hz' => ?_⟩
  rcases le_or_gt 0 z.re with h0 | h0
  · exact hG z h0
  · have hdist : dist z.re 0 < ε := by
      rw [Real.dist_0_eq_abs, abs_of_neg h0]
      linarith [min_le_left (ε / 2) (R / 2)]
    simpa using hεG hdist z.im (abs_le.1 hz')

/-- Linearity of the three-sided integral: let `0 < R`, `p ≤ q`, `c = p` or `c = q`, and `c ≠ 0`,
let `U` contain the closed rectangle `[p, q] × [-R, R]`, and let `Φ` and `Ψ` be continuous on
`U \ {0}`. If `Θ = Φ + a * Ψ` on `U \ {0}`, then the integral of `Θ` is that of `Φ` plus `a` times
that of `Ψ`. -/
private lemma newman_J_linear {Θ Φ Ψ : ℂ → ℂ} {U : Set ℂ} (hΦ : ContinuousOn Φ (U \ {0}))
    (hΨ : ContinuousOn Ψ (U \ {0})) (a : ℂ) (h : ∀ z ∈ U \ {0}, Θ z = Φ z + a * Ψ z) {R p q c : ℝ}
    (hR : 0 < R) (hpq : p ≤ q) (hc : c = p ∨ c = q) (hc0 : c ≠ 0)
    (hU : ∀ z : ℂ, p ≤ z.re → z.re ≤ q → |z.im| ≤ R → z ∈ U) (ε : ℂ) :
    newman_J Θ R p q c ε = newman_J Φ R p q c ε + a * newman_J Ψ R p q c ε := by
  have line {L : ℝ → ℂ} (hL : Continuous L) {u v : ℝ} (hLU : ∀ t ∈ uIcc u v, L t ∈ U \ {0}) :
      ∫ t in u..v, Θ (L t) = (∫ t in u..v, Φ (L t)) + a * ∫ t in u..v, Ψ (L t) := by
    have hi {Ξ : ℂ → ℂ} (hΞ : ContinuousOn Ξ (U \ {0})) :
        IntervalIntegrable (fun t => Ξ (L t)) volume u v :=
      (hΞ.comp hL.continuousOn hLU).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi hΦ) ((hi hΨ).const_mul a)]
    exact intervalIntegral.integral_congr fun t ht => h _ (hLU t ht)
  have hor (s : ℝ) (hs : |s| = R) := line (L := fun x => x + s * Complex.I) (by fun_prop)
    (u := p) (v := q) fun x hx => by
      rw [uIcc_of_le hpq] at hx
      exact ⟨hU _ (by simpa using hx.1) (by simpa using hx.2) (by simp [hs]),
        newman_hor_ne (abs_pos.1 (hs ▸ hR)) x⟩
  have ver := line (L := fun y => c + y * Complex.I) (by fun_prop) (u := -R) (v := R) fun y hy => by
    rw [uIcc_of_le (neg_le_self hR.le)] at hy
    exact ⟨hU _ (by rcases hc with rfl | rfl <;> simp [hpq])
      (by rcases hc with rfl | rfl <;> simp [hpq]) (by simpa using abs_le.2 hy),
        newman_ver_ne hc0 y⟩
  unfold newman_J
  rw [hor (-R) (by simp [hR.le]), hor R (abs_of_pos hR), ver]
  ring

/-- Cauchy's formula for Newman's integrand on the boundary of `[-δ, R] × [-R, R]`, cut at
`Re z = 0`: if `0 < δ`, `0 < R` and `H` is differentiable on an open set containing the closed
rectangle, then the right and left parts add up to `2 * π * I * H 0`. -/
private lemma newman_cauchy {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hH : DifferentiableOn ℂ H U)
    (T : ℝ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hmem : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → z ∈ U) :
    newman_J (newman_F H T R) R 0 R R Complex.I +
      newman_J (newman_F H T R) R (-δ) 0 (-δ) (-Complex.I) = 2 * Real.pi * Complex.I * H 0 := by
  have hr : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ R → |z.im| ≤ R → z ∈ U := fun z h => hmem z (by linarith)
  have hl : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| ≤ R → z ∈ U :=
    fun z h1 h2 => hmem z h1 (h2.trans hR.le)
  set Φ : ℂ → ℂ := fun z => H z * (Complex.exp (z * T) * (1 + z ^ 2 / (R : ℂ) ^ 2)) with hΦ
  have hΦ0 : Φ 0 = H 0 := by simp [hΦ]
  have hD : DifferentiableOn ℂ (dslope Φ 0) U := (Complex.differentiableOn_dslope
    (hU.mem_nhds (hr 0 le_rfl hR.le (by simpa using hR.le)))).2 (hH.mul (by fun_prop))
  -- Away from `0`, the integrand is `dslope Φ 0 z + H 0 / z`.
  have hsplit : ∀ z ∈ U \ {0}, newman_F H T R z = dslope Φ 0 z + H 0 * (1 / z) := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    rw [dslope_of_ne _ hz0, slope_def_field, hΦ0, sub_zero]
    simp only [newman_F, newman_kernel, hΦ]
    field_simp
    ring
  have hDc := hD.continuousOn.mono (sdiff_subset (t := {0}))
  have hinv : ContinuousOn (fun z : ℂ => 1 / z) (U \ {0}) :=
    continuousOn_const.div continuousOn_id fun z hz => hz.2
  rw [newman_J_linear hDc hinv _ hsplit hR hR.le (.inr rfl) hR.ne' hr,
    newman_J_linear hDc hinv _ hsplit hR (neg_nonpos.2 hδ.le) (.inl rfl) (neg_ne_zero.2 hδ.ne') hl]
  -- The integral of `dslope Φ 0` around each part of the rectangle is `0`.
  have hCG {p q : ℝ} (hpq : p ≤ q) (h : ∀ z : ℂ, p ≤ z.re → z.re ≤ q → |z.im| ≤ R → z ∈ U) :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope Φ 0) ⟨p, -R⟩ ⟨q, R⟩
      (hD.mono fun z hz => by
        rw [Complex.mem_reProdIm, uIcc_of_le hpq, uIcc_of_le (neg_le_self hR.le)] at hz
        exact h z hz.1.1 hz.1.2 (abs_le.2 hz.2))
  have h1 := hCG hR.le hr
  have h2 := hCG (neg_nonpos.2 hδ.le) hl
  -- The integral of `1 / z` around the whole rectangle is `2 * π * I`.
  have hi (s : ℝ) (hs : s ≠ 0) (u v : ℝ) :
      IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + s * Complex.I)) volume u v :=
    (continuous_const.div (by fun_prop) (newman_hor_ne hs)).intervalIntegrable u v
  have h3 := PerronKernel.boundary_rect_one_div (neg_lt_zero.2 hδ) hR hR
  rw [← Complex.ofReal_neg, ← intervalIntegral.integral_add_adjacent_intervals
      (hi _ (neg_ne_zero.2 hR.ne') _ 0) (hi _ (neg_ne_zero.2 hR.ne') _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ hR.ne' _ 0) (hi _ hR.ne' _ _)] at h3
  simp only [newman_J, smul_eq_mul] at h1 h2 ⊢
  linear_combination h1 + h2 + H 0 * h3

/-- Norm bound for a three-sided integral with `0 < R` and `‖ε‖ = 1`: if the integral of `Φ` along
each horizontal side `Im z = ±R` has norm at most `A` and `‖Φ (c + y * I)‖ ≤ K` for `|y| ≤ R`, then
the three-sided integral has norm at most `2 * A + 2 * R * K`. -/
private lemma newman_J_norm_le {Φ : ℂ → ℂ} {R p q c A K : ℝ} {ε : ℂ} (hR : 0 < R) (hε : ‖ε‖ = 1)
    (hhor : ∀ s : ℝ, |s| = R → ‖∫ x : ℝ in p..q, Φ (x + s * Complex.I)‖ ≤ A)
    (hver : ∀ y : ℝ, |y| ≤ R → ‖Φ (c + y * Complex.I)‖ ≤ K) :
    ‖newman_J Φ R p q c ε‖ ≤ 2 * A + 2 * R * K := by
  have hv : ‖∫ y : ℝ in (-R)..R, Φ (c + y * Complex.I)‖ ≤ K * |R - -R| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => hver y <| by
      rw [uIoc_of_le (neg_le_self hR.le)] at hy
      exact abs_le.2 ⟨hy.1.le, hy.2⟩
  rw [sub_neg_eq_add, abs_of_pos (by positivity)] at hv
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hε, one_mul]
  linarith [norm_sub_le_of_le (hhor (-R) (by simp [hR.le])) (hhor R (abs_of_pos hR))]

/-- Norm bound `10 * B / R` for the three-sided integral of Newman's integrand, where `0 < R`,
`0 ≤ B`, `‖ε‖ = 1`, `|q - p| = R` and `|c| = R`, if `‖H z * exp (z * T)‖ ≤ B / |Re z|` for every `z`
such that `Re z ≠ 0` and either `Re z = c` or `Re z ∈ uIoc p q`. -/
private lemma newman_J_F_norm_le {H : ℂ → ℂ} {T B R p q c : ℝ} {ε : ℂ} (hR : 0 < R) (hB : 0 ≤ B)
    (hε : ‖ε‖ = 1) (hpq : |q - p| = R) (hc : |c| = R)
    (hH : ∀ z : ℂ, z.re ≠ 0 → z.re = c ∨ z.re ∈ uIoc p q →
      ‖H z * Complex.exp (z * T)‖ ≤ B / |z.re|) :
    ‖newman_J (newman_F H T R) R p q c ε‖ ≤ 10 * B / R := by
  have hc0 : c ≠ 0 := abs_pos.1 (hc ▸ hR)
  refine (newman_J_norm_le (A := 2 * B / R ^ 2 * R) (K := B / R * (3 / R)) hR hε (fun s hs => ?_)
    fun y hy => ?_).trans_eq (by field_simp; ring)
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B / R ^ 2)
      fun x hx => ?_).trans_eq (by rw [hpq])
    have hk := newman_kernel_norm_horizontal hR hs x
    rw [newman_F, norm_mul]
    -- The kernel vanishes at `x = 0`.
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [abs_zero, mul_zero, zero_div] at hk
      rw [le_antisymm hk (norm_nonneg _), mul_zero]
      positivity
    · have hb := hH (x + s * Complex.I) (by simpa using hx0) (.inr (by simpa using hx))
      rw [show ((x : ℂ) + s * Complex.I).re = x by simp] at hb
      refine (mul_le_mul hb hk (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
  · have hb := hH (c + y * Complex.I) (by simpa using hc0) (.inl (by simp))
    have hk := newman_kernel_norm_vertical hc0 hc.le hy
    rw [show ((c : ℂ) + y * Complex.I).re = c by simp, hc] at hb
    rw [hc] at hk
    rw [newman_F, norm_mul]
    exact mul_le_mul hb hk (norm_nonneg _) (by positivity)

/-- Newman's estimate up to the left part of the contour: `2 * π * ‖G 0 - ∫ t in 0..T, f t‖` is at
most `20 * B / R` plus the norm of the left part `newman_J (newman_F G T R) R (-δ) 0 (-δ) (-I)` of
the contour integral for `G`. Here `0 < δ < R`, `0 ≤ T`, `0 ≤ B`, the function `f` is almost
everywhere strongly measurable on `(0, ∞)` with `‖f t‖ ≤ B` for `t ≥ 0`, it has Laplace transform
`G s` at every `s` with `Re s > 0`, and `G` is analytic at every point of `[-δ, R] × [-R, R]`. -/
private lemma newman_bound_of_left {f : ℝ → ℂ} {B : ℝ}
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    {G : ℂ → ℂ} (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    {R δ T : ℝ} (hδ : 0 < δ) (hδR : δ < R) (hT : 0 ≤ T)
    (hmem : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → AnalyticAt ℂ G z) :
    2 * Real.pi * ‖G 0 - ∫ t in (0 : ℝ)..T, f t‖ ≤
      20 * B / R + ‖newman_J (newman_F G T R) R (-δ) 0 (-δ) (-Complex.I)‖ := by
  have hR := hδ.trans hδR
  have hGd : DifferentiableOn ℂ G {z | AnalyticAt ℂ G z} :=
    fun z hz => (AnalyticAt.differentiableAt hz).differentiableWithinAt
  have hgd := newman_partial_differentiable hfmeas hB hbound hT
  set g := newman_partial f T with hg
  have hg0 : g 0 = ∫ t in (0 : ℝ)..T, f t := by simp [hg, newman_partial]
  -- Cauchy's formula for `G` up to `Re z = -δ`, and for the entire function `g_T` up to
  -- `Re z = -R`.
  have h1 := newman_cauchy (isOpen_analyticAt ℂ G) hGd T hδ hR hmem
  have h2 := newman_cauchy isOpen_univ hgd.differentiableOn T hR hR fun _ _ _ _ => trivial
  -- On the right part, the integrand of `G - g_T` is the difference of those of `G` and `g_T`.
  have hc {H : ℂ → ℂ} (hH : ContinuousOn H {z | AnalyticAt ℂ G z}) :
      ContinuousOn (newman_F H T R) ({z | AnalyticAt ℂ G z} \ {0}) :=
    ((hH.mono sdiff_subset).mul (by fun_prop)).mul
      (ContinuousOn.div (by fun_prop) continuousOn_id fun z hz => hz.2)
  have h3 := newman_J_linear (Θ := newman_F (G - g) T R) (hc hGd.continuousOn)
    (hc hgd.continuous.continuousOn) (-1) (fun z _ => by simp only [newman_F, Pi.sub_apply]; ring)
    hR hR.le (.inr rfl) hR.ne' (fun z h => hmem z (by linarith)) Complex.I
  have key : 2 * Real.pi * Complex.I * (G 0 - g 0) =
      newman_J (newman_F (G - g) T R) R 0 R R Complex.I
        + newman_J (newman_F G T R) R (-δ) 0 (-δ) (-Complex.I)
        - newman_J (newman_F g T R) R (-R) 0 (-R) (-Complex.I) := by
    linear_combination h2 - h1 - h3
  -- The right part for `G - g_T` and the left part for `g_T` are each at most `10 * B / R`.
  have hright : ‖newman_J (newman_F (G - g) T R) R 0 R R Complex.I‖ ≤ 10 * B / R :=
    newman_J_F_norm_le hR hB Complex.norm_I (by simp [hR.le]) (abs_of_pos hR) fun z _ hz => by
      have hre : 0 < z.re := by
        rw [uIoc_of_le hR.le] at hz
        exact hz.elim (·.symm ▸ hR) (·.1)
      rw [abs_of_pos hre]
      exact newman_tail_bound hbound hG hT hre
  have hleft : ‖newman_J (newman_F g T R) R (-R) 0 (-R) (-Complex.I)‖ ≤ 10 * B / R :=
    newman_J_F_norm_le hR hB (by simp) (by simp [hR.le]) (by simp [hR.le]) fun z hz0 hz => by
      have hre : z.re < 0 := by
        rw [uIoc_of_le (neg_nonpos.2 hR.le)] at hz
        exact hz.elim (·.symm ▸ neg_neg_of_pos hR) (lt_of_le_of_ne ·.2 hz0)
      rw [abs_of_neg hre]
      exact newman_partial_bound_left hB hbound hT hre
  calc 2 * Real.pi * ‖G 0 - ∫ t in (0 : ℝ)..T, f t‖
      = ‖2 * Real.pi * Complex.I * (G 0 - g 0)‖ := by simp [hg0, abs_of_pos Real.pi_pos]
    _ ≤ 10 * B / R + ‖newman_J (newman_F G T R) R (-δ) 0 (-δ) (-Complex.I)‖ + 10 * B / R := by
        rw [key]
        exact norm_sub_le_of_le (norm_add_le_of_le hright le_rfl) hleft
    _ = 20 * B / R + ‖newman_J (newman_F G T R) R (-δ) 0 (-δ) (-Complex.I)‖ := by ring

/-- **Newman's estimate with a specified rectangle.** Let $f : \mathbb R \to \mathbb C$ be
almost everywhere strongly measurable on $(0,\infty)$, with $|f(t)| \le B$ for $t \ge 0$,
where $B \ge 0$. Let $G : \mathbb C \to \mathbb C$ satisfy
$G(z) = \int_0^\infty e^{-zt} f(t)\,dt$ with absolute convergence for $\operatorname{Re} z > 0$.
Suppose $0 < \delta < R$ and $G$ is analytic at every point of the rectangle
$-\delta \le \operatorname{Re} z \le R$, $|\operatorname{Im} z| \le R$, with $|G| \le M$ on its
portion in $\operatorname{Re} z \le 0$, where $M \ge 0$. Then for every $T \ge 0$,

$$
2\pi \left|G(0)-\int_0^T f(t)\,dt\right| \le
\frac{20B}{R} + \frac{4M\delta^2}{R^2} + \frac{10 R M}{\delta} e^{-\delta T}.
$$
-/
theorem newman_tauberian_bound_of_norm_le (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ) (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    (R δ M T : ℝ) (hδ : 0 < δ) (hδR : δ < R) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hmem : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → AnalyticAt ℂ G z)
    (hleft : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| ≤ R → ‖G z‖ ≤ M) :
    2 * Real.pi * ‖G 0 - ∫ t in (0 : ℝ)..T, f t‖ ≤
      20 * B / R + 4 * M * δ ^ 2 / R ^ 2 + 10 * R * M / δ * Real.exp (-δ * T) := by
  have hR := hδ.trans hδR
  refine (newman_bound_of_left hfmeas hB hbound hG hδ hδR hT hmem).trans ((add_le_add le_rfl
    (newman_J_norm_le (A := M * 1 * (2 * δ / R ^ 2) * δ) (K := M * Real.exp (-δ * T) * (3 / δ)) hR
      (by simp) (fun s hs => ?_) fun y hy => ?_)).trans ?_)
  · -- The kernel vanishes at `±iR`, giving an extra factor of `δ / R` on the horizontal sides.
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * 1 * (2 * δ / R ^ 2))
      fun x hx => ?_).trans_eq (by simp [hδ.le])
    rw [uIoc_of_le (neg_nonpos.2 hδ.le)] at hx
    have hx' : |x| ≤ δ := by
      rw [abs_of_nonpos hx.2]
      linarith [hx.1]
    have hg := hleft (x + s * Complex.I) (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [hs])
    have he : Real.exp ((x + s * Complex.I : ℂ).re * T) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by simpa using hx.2) hT)
    have hk := (newman_kernel_norm_horizontal hR hs x).trans
      (by gcongr : 2 * |x| / R ^ 2 ≤ 2 * δ / R ^ 2)
    rw [newman_F, norm_mul, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
    gcongr
  · have hg := hleft (((-δ : ℝ) : ℂ) + y * Complex.I) (by simp) (by simpa using hδ.le)
      (by simpa using hy)
    have hk := newman_kernel_norm_vertical (neg_ne_zero.2 hδ.ne')
      (by simpa [abs_of_pos hδ] using hδR.le) hy
    rw [abs_neg, abs_of_pos hδ] at hk
    rw [newman_F, norm_mul, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal,
      show (((-δ : ℝ) : ℂ) + y * Complex.I).re = -δ by simp]
    gcongr
  · have : 0 ≤ R * M / δ * Real.exp (-δ * T) := by positivity
    linear_combination 4 * this

/-- **Newman's estimate at finite height.** Let $B,M \ge 0$, $0 < \delta < R$ and $T > 0$.
Let $f : \mathbb{R} \to \mathbb{C}$ be almost everywhere strongly measurable with respect to
Lebesgue measure on $(0,\infty)$ and satisfy $|f(t)| \le B$ for every $t \ge 0$.
Suppose that for every $z$ with $\operatorname{Re} z > 0$, the Laplace transform of $f$
converges absolutely and equals $G(z)$, and that $G : \mathbb{C} \to \mathbb{C}$ is analytic
at every point of the closed rectangle $[-\delta,R] \times [-R,R]$.

For the kernel $K_R(z) = (1 + z^2/R^2)/z$, assume $|G(z)K_R(z)| \le M$ on the segment
$\operatorname{Re} z = -\delta$, $|\operatorname{Im} z| \le R$ and on both segments
$\operatorname{Im} z = \pm R$, $-\delta \le \operatorname{Re} z \le 0$. Then
$$2\pi \left|G(0) - \int_0^T f(t)\,dt\right| \le 20 B/R + 2 M/T + 2 R M e^{-\delta T}.$$ -/
theorem newman_tauberian_bound (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ) (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s))
    (R δ M T : ℝ) (hδ : 0 < δ) (hδR : δ < R) (hM : 0 ≤ M) (hT : 0 < T)
    (hmem : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → |z.im| ≤ R → AnalyticAt ℂ G z)
    (hleft : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| ≤ R → (z.re = -δ ∨ |z.im| = R) →
      ‖G z * ((1 + z ^ 2 / (R : ℂ) ^ 2) / z)‖ ≤ M) :
    2 * Real.pi * ‖G 0 - ∫ t in (0 : ℝ)..T, f t‖ ≤
      20 * B / R + 2 * M / T + 2 * R * M * Real.exp (-δ * T) := by
  have hR := hδ.trans hδR
  have hnorm (z : ℂ) : ‖newman_F G T R z‖ = ‖G z * newman_kernel R z‖ * Real.exp (z.re * T) := by
    rw [newman_F, mul_right_comm, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
  refine (newman_bound_of_left hfmeas hB hbound hG hδ hδR hT.le hmem).trans ((add_le_add le_rfl
    (newman_J_norm_le (A := M / T) (K := M * Real.exp (-δ * T)) hR (by simp) (fun s hs => ?_)
      fun y hy => ?_)).trans_eq (by ring))
  · -- The integrand is at most `M * exp (T * x)`, whose integral is at most `M / T`.
    refine (intervalIntegral.norm_integral_le_of_norm_le (neg_nonpos.2 hδ.le)
      (g := fun x => M * Real.exp (T * x)) (ae_of_all _ fun x hx => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
    · have h := hleft (x + s * Complex.I) (by simpa using hx.1.le) (by simpa using hx.2)
        (by simp [hs]) (.inr (by simpa using hs))
      rw [hnorm, show ((x : ℂ) + s * Complex.I).re = x by simp, mul_comm x]
      exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hT.ne',
        smul_eq_mul, mul_zero, integral_exp, Real.exp_zero, div_eq_mul_inv]
      gcongr
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_nonneg _))
  · have h := hleft (((-δ : ℝ) : ℂ) + y * Complex.I) (by simp) (by simpa using hδ.le)
      (by simpa using hy) (.inl (by simp))
    rw [hnorm, show (((-δ : ℝ) : ℂ) + y * Complex.I).re = -δ by simp]
    exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)

/-- **Newman's Tauberian theorem.** Let $f : \mathbb{R} \to \mathbb{C}$ be almost everywhere
strongly measurable on $(0, \infty)$ and bounded on $[0, \infty)$: for some real $B \ge 0$,
$|f(t)| \le B$ for all $t \ge 0$. Let $G : \mathbb{C} \to \mathbb{C}$ be analytic at every point
of the closed half-plane $\{s : \operatorname{Re} s \ge 0\}$, and suppose that for every $s$
with $\operatorname{Re} s > 0$ the Laplace transform of $f$ converges at $s$ and equals $G(s)$.
Then $\int_0^T f(t)\,dt \to G(0)$ as $T \to \infty$. -/
theorem newman_tauberian (f : ℝ → ℂ) (B : ℝ)
    (hfmeas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hB : 0 ≤ B) (hbound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    (G : ℂ → ℂ)
    (hG_analytic : AnalyticOnNhd ℂ G {s | 0 ≤ s.re})
    (hG : ∀ s : ℂ, 0 < s.re → HasLaplace f s (G s)) :
    Filter.Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, f t)
      Filter.atTop (𝓝 (G 0)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hπε : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  obtain ⟨R, hBR, hR⟩ : ∃ R : ℝ, 20 * B / R < Real.pi * ε ∧ 0 < R :=
    (((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const hπε).and
      (eventually_gt_atTop 0)).exists
  obtain ⟨δ, hδ, hδR, hmem⟩ := newman_exists_delta hG_analytic hR
  -- `G * k_R` is bounded on the left part of the contour, which is compact and avoids `0`.
  have hK : IsCompact ((Icc (-δ) 0 ×ℂ Icc (-R) R) ∩ {z | z.re = -δ ∨ |z.im| = R}) :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_right
      ((isClosed_eq Complex.continuous_re continuous_const).union
        (isClosed_eq Complex.continuous_im.abs continuous_const))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => G z * ((1 + z ^ 2 / (R : ℂ) ^ 2) / z)) fun z hz =>
      ((hmem z hz.1.1.1 (hz.1.1.2.trans hR.le) (abs_le.2 hz.1.2)).continuousAt.mul
        (ContinuousAt.div (by fun_prop) continuousAt_id (by
          rintro rfl
          rcases hz.2 with h | h <;> simp at h <;> linarith))).continuousWithinAt
  have hlim : Tendsto (fun T : ℝ => 2 * |M| / T + 2 * R * |M| * Real.exp (-δ * T)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul
        (2 * R * |M|))
  filter_upwards [hlim.eventually_lt_const hπε, eventually_gt_atTop 0] with T hT hT0
  have h := newman_tauberian_bound f B hfmeas hB hbound G hG R δ |M| T hδ hδR (abs_nonneg M) hT0
    hmem fun z h1 h2 h3 h4 => (hM z ⟨⟨⟨h1, h2⟩, abs_le.1 h3⟩, h4⟩).trans (le_abs_self M)
  rw [dist_comm, dist_eq_norm]
  exact lt_of_mul_lt_mul_left (by linarith : _ < 2 * Real.pi * ε) Real.two_pi_pos.le
