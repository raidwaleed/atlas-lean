/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.ModifiedGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convolution of the compact kernel with the final density

Rescaling by the square root of age yields a fixed integrable Gaussian majorant
of mass one. The smoothed cutoff loses at most three times its threshold, so
the rescaled loss tends to zero pointwise. This proves the pointwise limit of
the convolution and bounds it from above uniformly in age.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

/-- Convolution of the compact kernel with the restriction of a density to the
closed unit disk. -/
@[expose] public noncomputable def mixed (v : ℝ) (f : E → ℝ) (a : ℝ) (x : E) : ℝ :=
  ∫ y in Metric.closedBall (0 : E) 1, f y * mixingKernel v a (x - y)

/-- Age-independent support radius for the convolution at positive speed. -/
@[expose] public noncomputable def mixingRadius (v : ℝ) : ℝ :=
  2 + (kernelFloor * v ^ 2 / 2)⁻¹

/-- The coefficient of the later-age central lower estimate. -/
@[expose] public noncomputable def mixingGain : ℝ := kernelFloor * Real.pi / 8

variable {v a θ : ℝ} {f : E → ℝ}

private noncomputable def gaussian (z : E) : ℝ :=
  Real.exp (-(1 / 4 : ℝ) * ‖z‖ ^ 2) / (4 * Real.pi)

private lemma gaussian_mass : (∫ z, gaussian z) = 1 := by
  unfold gaussian
  rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm
    (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num
  field_simp

private lemma gaussian_integrable : Integrable gaussian := by
  by_contra h
  have := gaussian_mass
  rw [integral_undef h] at this
  exact zero_ne_one this

private noncomputable def rescaled (v a : ℝ) (z : E) :=
  Real.exp (-4 * (v * √a) - (1 + v * √a) * ‖z‖ ^ 2 / 4) / (4 * Real.pi)

private lemma rescale_gaussian (v : ℝ) (ha : 0 < a) (z : E) :
    a * modifiedGaussian v a (√a • z) = rescaled v a z := by
  unfold modifiedGaussian rescaled
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ha.le,
    show (1 + v * √a) * (a * ‖z‖ ^ 2) / (4 * a) = (1 + v * √a) * ‖z‖ ^ 2 / 4 by
      field_simp]
  field_simp

private lemma scaled_bounds (hv : 0 < v) (ha : 0 < a) (z : E) :
    0 ≤ a * mixingKernel v a (√a • z) ∧ a * mixingKernel v a (√a • z) ≤ gaussian z := by
  obtain ⟨h₀, h₁⟩ := mixingKernel_bounds hv ha (√a • z)
  refine ⟨mul_nonneg ha.le h₀, (mul_le_mul_of_nonneg_left h₁ ha.le).trans ?_⟩
  rw [rescale_gaussian v ha]
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 4 * Real.pi)
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ v * √a := by positivity
  linarith only [h, mul_nonneg h (sq_nonneg ‖z‖)]

private lemma scaled_limit (hv : 0 < v) (z : E) :
    Tendsto (fun a ↦ a * mixingKernel v a (√a • z)) (𝓝[>] 0) (𝓝 (gaussian z)) := by
  let b := kernelFloor * v ^ 2 / 2
  have hb : 0 < b := by unfold b; have := kernelFloor_pos; positivity
  have h : Continuous (fun a ↦ rescaled v a z - a * (3 * b)) := by
    unfold rescaled
    fun_prop
  have hl : Tendsto (fun a ↦ rescaled v a z - a * (3 * b)) (𝓝[>] 0) (𝓝 (gaussian z)) := by
    have he : rescaled v 0 z - 0 * (3 * b) = gaussian z := by
      unfold rescaled gaussian
      simp
      ring
    rw [← he]
    exact h.continuousWithinAt.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' := mem_Ioi.mp ha
    rw [← rescale_gaussian v ha', ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ ha'.le
    exact sub_le_iff_le_add.mpr ((le_max_left _ _).trans (deficit_bounds hb _).2.2)
  filter_upwards [self_mem_nhdsWithin] with a ha using (scaled_bounds hv ha z).2

private lemma rescale_mixed (v : ℝ) (ha : 0 < a)
    (hs : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) (x : E) :
    mixed v f a x = ∫ z, f (x - √a • z) * (a * mixingKernel v a (√a • z)) := by
  let G := fun z ↦ f (x - z) * mixingKernel v a z
  have h : mixed v f a x = ∫ z, G z := by
    rw [mixed, setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by simp [hs y hy]),
      ← integral_sub_left_eq_self G volume x]
    simp [G]
  have he := Measure.integral_comp_smul_of_nonneg volume G (√a) (hR := Real.sqrt_nonneg _)
  simp only [finrank_euclideanSpace_fin, Real.sq_sqrt ha.le, smul_eq_mul] at he
  rw [h, show (fun z ↦ f (x - √a • z) * (a * mixingKernel v a (√a • z))) =
    (fun z ↦ a * G (√a • z)) from funext fun z ↦ mul_left_comm _ _ _,
    integral_const_mul, he, mul_inv_cancel_left₀ ha.ne']

private lemma scaled_continuous (hv : 0 < v) (ha : 0 < a) (hf : Continuous f) (x : E) :
    Continuous (fun z ↦ f (x - √a • z) * (a * mixingKernel v a (√a • z))) := by
  have hc : Continuous (mixingKernel v a) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (mixingKernel_smooth hv (a, z) ha).continuousAt.comp
      (f := fun y ↦ (a, y)) (continuousAt_const.prodMk_nhds continuousAt_id)
  fun_prop

private lemma scaled_dominated (hv : 0 < v) (ha : 0 < a)
    (hb : ∀ y, f y ∈ Icc (0 : ℝ) (2 * θ)) (x z : E) :
    ‖f (x - √a • z) * (a * mixingKernel v a (√a • z))‖ ≤ 2 * θ * gaussian z := by
  obtain ⟨h₀, h₁⟩ := scaled_bounds hv ha z
  obtain ⟨hf, hf'⟩ := hb (x - √a • z)
  rw [Real.norm_of_nonneg (mul_nonneg hf h₀)]
  exact mul_le_mul hf' h₁ h₀ (hf.trans hf')

/-- For positive speed and a continuous density supported in the closed unit disk
and between `0` and `2θ`, the convolution converges pointwise to that density as
age tends to zero from above. -/
public theorem mixed_limit (hv : 0 < v) (hf : Continuous f)
    (hb : ∀ y, f y ∈ Icc (0 : ℝ) (2 * θ))
    (hs : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) (x : E) :
    Tendsto (fun a ↦ mixed v f a x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hi : Tendsto
      (fun a ↦ ∫ z, f (x - √a • z) * (a * mixingKernel v a (√a • z))) (𝓝[>] 0)
      (𝓝 (∫ z, f x * gaussian z)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _
      (gaussian_integrable.const_mul (2 * θ))
    · apply Eventually.of_forall
      intro z
      have h : Continuous (fun a ↦ f (x - √a • z)) := by fun_prop
      have hl : Tendsto (fun a ↦ f (x - √a • z)) (𝓝[>] 0) (𝓝 (f x)) := by
        simpa using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
      exact hl.mul (scaled_limit hv z)
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact (scaled_continuous hv ha hf x).aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with a ha using
      Eventually.of_forall (scaled_dominated hv ha hb x)
  rw [integral_const_mul, gaussian_mass, mul_one] at hi
  exact hi.congr' (mem_of_superset self_mem_nhdsWithin fun a ha ↦ (rescale_mixed v ha hs x).symm)

/-- At positive speeds and ages convolution preserves the bounds `0` and `2θ` on
a continuous density supported in the closed unit disk. -/
public theorem mixed_bounds (hv : 0 < v) (ha : 0 < a) (hf : Continuous f)
    (hb : ∀ y, f y ∈ Icc (0 : ℝ) (2 * θ))
    (hs : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) (x : E) :
    mixed v f a x ∈ Icc (0 : ℝ) (2 * θ) := by
  rw [rescale_mixed v ha hs]
  have hi := gaussian_integrable.const_mul (2 * θ)
  have hd := scaled_dominated hv ha hb x
  have hj := hi.mono' (scaled_continuous hv ha hf x).aestronglyMeasurable (Eventually.of_forall hd)
  refine ⟨integral_nonneg (fun z ↦ mul_nonneg (hb _).1 (scaled_bounds hv ha z).1), ?_⟩
  have h := integral_mono hj hi (fun z ↦ (le_abs_self _).trans (hd z))
  rwa [integral_const_mul, gaussian_mass, mul_one] at h

/-- The support radius is greater than one at every positive speed. -/
public lemma one_lt_mixingRadius (hv : 0 < v) : 1 < mixingRadius v := by
  unfold mixingRadius
  have := kernelFloor_pos
  exact lt_add_of_lt_of_nonneg one_lt_two (by positivity)

/-- At positive speeds and ages the convolution vanishes on and outside the
boundary of its fixed disk for any density. -/
public lemma mixed_zero (hv : 0 < v) (ha : 0 < a) (f : E → ℝ) {x : E}
    (hx : mixingRadius v ≤ ‖x‖) : mixed v f a x = 0 := by
  unfold mixed
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  let b := kernelFloor * v ^ 2 / 2
  have hb : 0 < b := by unfold b; have := kernelFloor_pos; positivity
  have h : 1 + b⁻¹ ≤ ‖x - y‖ := by
    change 2 + b⁻¹ ≤ ‖x‖ at hx
    linarith only [hx, hy, norm_sub_norm_le x y]
  have hn : 1 ≤ ‖x - y‖ := (le_add_of_nonneg_right (inv_nonneg.mpr hb.le)).trans h
  have hi : b⁻¹ ≤ ‖x - y‖ ^ 2 := by nlinarith
  rw [mixingKernel_zero hv ha (by
    change 1 ≤ b * ‖x - y‖ ^ 2
    exact (mul_inv_cancel₀ hb.ne').ge.trans (mul_le_mul_of_nonneg_left hi hb.le)), mul_zero]

/-- The coefficient of the later-age estimate lies in `(0,1]`. -/
public lemma mixingGain_mem : mixingGain ∈ Ioc (0 : ℝ) 1 := by
  unfold mixingGain kernelFloor
  refine ⟨by positivity, ?_⟩
  have h : Real.exp (-4 - (129 : ℝ) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  field_simp
  linarith

/-- At speeds in `(0,1]` and ages between one and two half ages, convolution
with a continuous nonnegative density of mass at least `πθ` supported in the
closed unit disk gives at least `mixingGain * θ * v²` on the closed disk of radius `128/v`. -/
public theorem mixed_lower (hv : 0 < v) (hv' : v ≤ 1) (ha : halfAge v ≤ a)
    (ht : a ≤ 2 * halfAge v) (hf : Continuous f) (hp : ∀ y, 0 ≤ f y)
    (hs : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) (hm : Real.pi * θ ≤ ∫ y, f y)
    {x : E} (hx : ‖x‖ ≤ 128 / v) : mixingGain * θ * v ^ 2 ≤ mixed v f a x := by
  let D := Metric.closedBall (0 : E) 1
  have hD : IsCompact D := isCompact_closedBall _ _
  have hc : Continuous (mixingKernel v a) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (mixingKernel_smooth hv (a, z) ((halfAge_pos hv).trans_le ha)).continuousAt.comp
      (f := fun y ↦ (a, y)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have hi : ∀ y ∈ D, kernelFloor * v ^ 2 / 8 ≤ mixingKernel v a (x - y) := by
    intro y hy
    apply mixingKernel_floor hv ha ht
    apply (norm_sub_le _ _).trans
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have ht' : 128 / v + 1 ≤ 129 / v := by field_simp; linarith
    exact (add_le_add hx hy).trans ht'
  have h := setIntegral_mono_on
    ((hf.mul continuous_const).continuousOn.integrableOn_compact (μ := volume) hD)
    ((hf.mul (hc.comp (continuous_const.sub continuous_id'))).continuousOn.integrableOn_compact hD)
    hD.measurableSet (fun y hy ↦ mul_le_mul_of_nonneg_left (hi y hy) (hp y))
  erw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero hs] at h
  apply le_trans _ h
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (by have := kernelFloor_pos; positivity))
  unfold mixingGain
  exact le_of_eq (by ring)

end FluxLimitedChemotaxis
