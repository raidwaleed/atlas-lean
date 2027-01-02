/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.Complex.HartogsSeparateAnalyticity
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Half-plane averages

The angle `2 arctan (u/s)` parametrizes the circle minus one point. Under this parametrization
the angle measure has a Cauchy density, and the Cayley map takes the circle to the imaginary
axis. Passing to the boundary in the disk mean inequality gives a half-plane inequality for
clipped logarithms. The same change of variables applied to a harmonic function gives the
kernel composition formula.
-/

open MeasureTheory Filter Set Metric Real InnerProductSpace
open Complex (I)
open scoped Topology

noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

/-- Cauchy density centered at zero, with scale the positive part of `s` (zero at scale zero). -/
@[expose] public def kernel (s : ℝ) := ProbabilityTheory.cauchyPDFReal 0 s.toNNReal

/-- The Cauchy average of the translate `u ↦ f (x + u)` at scale `s`. -/
@[expose] public def avg (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ u, kernel s u * f (x + u)

/-- Logarithm of the modulus after replacing moduli smaller than one by one. -/
@[expose] public def clip (z : ℂ) := log (max 1 ‖z‖)

variable {s t : ℝ}

/-- By `ProbabilityTheory.cauchyPDFReal_def`, the centered Cauchy density at positive scale
`s` is `s / (π (s² + x²))`. -/
public lemma kernel_eq (hs : 0 < s) (x : ℝ) : kernel s x = π⁻¹ * (s / (s ^ 2 + x ^ 2)) := by
  simp only [kernel, ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal _ hs.le, sub_zero,
    add_comm (x ^ 2), div_eq_mul_inv, mul_assoc]

private def angle (s u : ℝ) := 2 * arctan (u / s)
private def cayley (s : ℝ) (z : ℂ) := s * (z - 1) / (z + 1)

private lemma angle_image (hs : 0 < s) : angle s '' univ = Ioo (-π) π := by
  ext x
  constructor
  · rintro ⟨u, _, rfl⟩
    unfold angle
    constructor <;> linarith [neg_pi_div_two_lt_arctan (u / s), arctan_lt_pi_div_two (u / s)]
  · rintro ⟨hx, hx'⟩
    refine ⟨tan (x / 2) * s, mem_univ _, ?_⟩
    rw [angle, mul_div_cancel_right₀ _ hs.ne', arctan_tan (by linarith) (by linarith)]
    ring

private lemma angle_deriv (hs : 0 < s) (u : ℝ) :
    HasDerivAt (angle s) (2 * π * kernel s u) u := by
  have h := ((hasDerivAt_arctan' (u / s)).comp u ((hasDerivAt_id' u).div_const s)).const_mul 2
  convert h using 1
  · rfl
  rw [kernel_eq hs]
  field_simp

private lemma circle_param (hs : 0 < s) (r : ℝ) (F : ℂ → ℝ) :
    circleAverage F 0 r = ∫ u, kernel s u * F (circleMap 0 r (angle s u)) := by
  have hm : MonotoneOn (angle s) univ := by
    intro x _ y _ hxy
    exact mul_le_mul_of_nonneg_left (arctan_mono (div_le_div_of_nonneg_right hxy hs.le))
      (by norm_num)
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun u _ => (angle_deriv hs u).hasDerivWithinAt) hm (fun x => F (circleMap 0 r x))
  rw [angle_image hs, setIntegral_univ] at h
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun x => F (circleMap 0 r x)),
    zero_add, show 2 * π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo, h, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul]
  field_simp

private lemma cayley_boundary (hs : 0 < s) (u : ℝ) :
    circleMap 0 1 (angle s u) + 1 ≠ 0 ∧ cayley s (circleMap 0 1 (angle s u)) = u * I := by
  let a : ℂ := arctan (u / s)
  let z := Complex.exp (a * I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hc : Complex.cos a ≠ 0 := by
    rw [show a = ↑(arctan (u / s)) by rfl, ← Complex.ofReal_cos]
    exact_mod_cast (cos_arctan_pos _).ne'
  have ht : Complex.sin a / Complex.cos a = (u : ℂ) / s := by
    rw [← Complex.tan_eq_sin_div_cos, show a = ↑(arctan (u / s)) by rfl, ← Complex.ofReal_tan,
      tan_arctan, Complex.ofReal_div]
  have he : circleMap 0 1 (angle s u) = z * z := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, angle, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_assoc, two_mul, Complex.exp_add]
  have hp : z + z⁻¹ = 2 * Complex.cos a := by
    unfold z
    rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have hm : z - z⁻¹ = 2 * Complex.sin a * I := by
    unfold z
    rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [he, cayley, show z * z + 1 = z * (z + z⁻¹) by rw [mul_add, mul_inv_cancel₀ hz],
    show z * z - 1 = z * (z - z⁻¹) by rw [mul_sub, mul_inv_cancel₀ hz], hp, hm]
  refine ⟨mul_ne_zero hz (mul_ne_zero (by norm_num) hc), ?_⟩
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [div_eq_div_iff hc hs'] at ht
  field_simp
  linear_combination ht

private lemma cayley_inside (hs : 0 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (cayley s) z ∧ (cayley s z).re ≤ 0 := by
  have hn : z + 1 ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one] at hz
    exact lt_irrefl _ hz
  constructor
  · unfold cayley
    fun_prop (disch := assumption)
  · have hz' := pow_lt_pow_left₀ hz (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at hz'
    rw [cayley, Complex.div_re, ← add_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (Complex.normSq_nonneg _)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.add_re, Complex.mul_im,
      Complex.add_im]
    nlinarith [mul_le_mul_of_nonneg_left hz'.le hs.le]

private lemma boundary_average (hs : 0 < s) {F : ℂ → ℝ} {M : ℝ}
    (hc : ∀ z : ℂ, z.re ≤ 0 → ContinuousAt F z) (hb : ∀ z : ℂ, z.re ≤ 0 → |F z| ≤ M) :
    Tendsto (fun r => circleAverage (F ∘ cayley s) 0 r) (𝓝[<] 1)
      (𝓝 (∫ u : ℝ, kernel s u * F (u * I))) := by
  have hinside (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
      AnalyticAt ℂ (cayley s) (circleMap 0 r (angle s u)) ∧
      (cayley s (circleMap 0 r (angle s u))).re ≤ 0 := by
    have h := circleMap_mem_sphere (0 : ℂ) hr.1.le (angle s u)
    rw [mem_sphere, dist_zero_right] at h
    exact cayley_inside hs (h.trans_lt hr.2)
  simp_rw [circle_param hs]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => kernel s u * M) ?_ ?_
    (ProbabilityTheory.integrable_cauchyPDFReal (γ := s.toNNReal) 0 |>.mul_const M) ?_
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    have h : Continuous (fun u => F (cayley s (circleMap 0 r (angle s u)))) := by
      refine continuous_iff_continuousAt.mpr fun u => ?_
      obtain ⟨ha, he⟩ := hinside r hr u
      have hmap : ContinuousAt (fun x => circleMap 0 r (angle s x)) u := by
        unfold angle
        fun_prop
      exact (hc _ he).tendsto.comp (ha.continuousAt.tendsto.comp hmap.tendsto)
    exact ((ProbabilityTheory.measurable_cauchyPDFReal 0 s.toNNReal).mul
      h.measurable).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    filter_upwards with u
    have hp : 0 ≤ kernel s u := by rw [kernel_eq hs]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hb _ (hinside r hr u).2) hp
  · filter_upwards with u
    obtain ⟨hn, he⟩ := cayley_boundary hs u
    have ha : ContinuousAt (fun r => cayley s (circleMap 0 r (angle s u))) 1 := by
      unfold cayley
      fun_prop (disch := assumption)
    have h := hc ((u : ℂ) * I) (by simp)
    rw [← he] at h ⊢
    exact tendsto_const_nhds.mul ((h.tendsto.comp ha.tendsto).mono_left nhdsWithin_le_nhds)

private def pole (t x : ℝ) (z : ℂ) := (π : ℂ)⁻¹ / ((t : ℂ) - z - x * I)

private lemma pole_regular (ht : 0 < t) (x : ℝ) {z : ℂ} (hz : z.re ≤ 0) :
    AnalyticAt ℂ (pole t x) z ∧ |(pole t x z).re| ≤ π⁻¹ / t := by
  have h : t ≤ ‖(t : ℂ) - z - x * I‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    linarith
  have hn := norm_pos_iff.mp (ht.trans_le h)
  constructor
  · unfold pole
    fun_prop (disch := assumption)
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [pole, norm_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
    exact div_le_div_of_nonneg_left (by positivity) ht h

private lemma pole_value (ht : 0 < t) (x : ℝ) {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    (pole t x (-(a : ℂ) + u * I)).re = kernel (a + t) (x + u) := by
  rw [pole, ← Complex.ofReal_inv, Complex.div_re, kernel_eq (by positivity), Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
    Complex.add_im, zero_mul, zero_div, add_zero, mul_zero, mul_one, zero_add, sub_zero, neg_zero]
  ring_nf

/-- Cauchy averaging at positive scale `s` sends the centered Cauchy density of positive scale
`t` to the one of scale `s + t`. -/
public theorem avg_kernel (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    avg s (kernel t) x = kernel (s + t) x := by
  let F := fun z => (pole t x z).re
  have h := boundary_average (F := F) hs
    (fun _ hz => Complex.continuous_re.continuousAt.comp (pole_regular ht x hz).1.continuousAt)
    (fun _ hz => (pole_regular ht x hz).2)
  have hlim : Tendsto (fun r => circleAverage (F ∘ cayley s) 0 r) (𝓝[<] 1)
      (𝓝 (kernel (s + t) x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hmem
    obtain ⟨hr', hr⟩ := hmem
    have hh : HarmonicOnNhd (F ∘ cayley s) (closedBall 0 |r|) := by
      intro z hz
      rw [mem_closedBall, dist_zero_right, abs_of_pos hr'] at hz
      obtain ⟨ha, hb⟩ := cayley_inside hs (hz.trans_lt hr)
      exact ((pole_regular ht x hb).1.comp ha).harmonicAt_re
    rw [hh.circleAverage_eq]
    simpa [F, cayley] using (pole_value ht x hs.le 0).symm
  have heq (u : ℝ) : F (u * I) = kernel t (x + u) := by
    simpa [F] using pole_value ht x (le_refl (0 : ℝ)) u
  simp_rw [heq] at h
  exact tendsto_nhds_unique h hlim

/-- For a function analytic at every point of the closed left half-plane with bounded clipped
logarithm there, the clipped logarithm at `-s`, `s > 0`, is bounded by its Cauchy average at
scale `s` along the imaginary axis. -/
public theorem clip_le_avg (hs : 0 < s) {G : ℂ → ℂ} {M : ℝ}
    (hG : ∀ z : ℂ, z.re ≤ 0 → AnalyticAt ℂ G z) (hb : ∀ z : ℂ, z.re ≤ 0 → clip (G z) ≤ M) :
    clip (G (-(s : ℂ))) ≤ ∫ u : ℝ, kernel s u * clip (G (u * I)) := by
  have hc (z : ℂ) (hz : z.re ≤ 0) : ContinuousAt (clip ∘ G) z := by
    exact (continuousAt_const.max (hG z hz).continuousAt.norm).log
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  have hh : ∀ z : ℂ, z.re ≤ 0 → |(clip ∘ G) z| ≤ M := by
    intro z hz
    rw [Function.comp_apply, abs_of_nonneg (show 0 ≤ clip (G z) from log_nonneg (le_max_left _ _))]
    exact hb z hz
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (boundary_average hs hc hh)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hmem
  obtain ⟨hr', hr⟩ := hmem
  have h : AnalyticOnNhd ℂ (G ∘ cayley s) (closedBall 0 |r|) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right, abs_of_pos hr'] at hz
    obtain ⟨ha, hb'⟩ := cayley_inside hs (hz.trans_lt hr)
    exact (hG _ hb').comp ha
  rw [abs_of_pos hr'] at h
  have h' := MathlibExt.Analysis.Complex.HartogsWanted.hartogs_posLog_norm_le_circleAverage hr' h
  simp only [Real.posLog_eq_log_max_one (norm_nonneg _), Function.comp_apply,
    show cayley s 0 = -(s : ℂ) by simp [cayley]] at h'
  exact h'

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
