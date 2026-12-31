/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.TwistedPartials
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entire functions on complex lines through real points

A disk bound on the integrand controls its derivative on a smaller disk. Consequently
a real translation identity for an integral extends to complex translations under only
local integral majorants for the values of its integrand.
-/

open MeasureTheory Filter Topology Metric Set Complex

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point `x + z v` in real and imaginary coordinates for real vectors `x,v`. -/
@[expose] public noncomputable def linePoint (x v : E) (z : ℂ) : E × E :=
  (x + z.re • v, z.im • v)

/-- Complex differentiability on every line through a real base point in a real direction. -/
public abbrev EntireLines (F : E × E → ℂ) : Prop :=
  ∀ x v, Differentiable ℂ (fun z ↦ F (linePoint x v z))

/-- Real differentiability and the Cauchy--Riemann equation in each real direction
imply complex differentiability on every such line. -/
public theorem entireLines_of_partial {F : E × E → ℂ} (hf : Differentiable ℝ F)
    (he : ∀ z v, partialPair I v F z = 0) : EntireLines F := by
  intro x v z
  have h := ((reCLM.hasFDerivAt (x := z)).smul_const v).const_add x
  have hd := (hf (linePoint x v z)).hasFDerivAt.comp z
    (h.prodMk ((imCLM.hasFDerivAt (x := z)).smul_const v))
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hd.differentiableAt, ?_⟩
  change fderiv ℝ (F ∘ linePoint x v) z I = I • fderiv ℝ (F ∘ linePoint x v) z 1
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, reCLM_apply, imCLM_apply, I_re, I_im, one_im, one_re,
    zero_smul, one_smul, smul_eq_mul]
  have h0 := he (linePoint x v z) v
  unfold partialPair at h0
  rw [show fderiv ℝ F (linePoint x v z) (v, 0) = _ from eq_neg_of_add_eq_zero_left h0,
    mul_neg, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg]

private lemma deriv_measurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℂ → X → ℂ} (hm : ∀ z, AEStronglyMeasurable (f z) μ)
    (hd : ∀ x, Differentiable ℂ (fun z ↦ f z x)) (z : ℂ) :
    AEStronglyMeasurable (fun x ↦ deriv (fun w ↦ f w x) z) μ := by
  refine aestronglyMeasurable_of_tendsto_ae (u := 𝓝[≠] (0 : ℂ))
    (f := fun t x ↦ t⁻¹ • (f (z + t) x - f z x))
    (fun t ↦ ((hm (z + t)).fun_sub (hm z)).fun_const_smul t⁻¹)
    (Eventually.of_forall fun x ↦ ?_)
  exact (hd x z).hasDerivAt.tendsto_slope_zero

private lemma integral_entire {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℂ → X → ℂ} (hm : ∀ z, AEStronglyMeasurable (f z) μ)
    (hd : ∀ x, Differentiable ℂ (fun z ↦ f z x))
    (hb : ∀ R : ℝ, 0 < R → ∃ b : X → ℝ, Integrable b μ ∧ ∀ x z, ‖z‖ ≤ R → ‖f z x‖ ≤ b x) :
    Differentiable ℂ (fun z ↦ ∫ x, f z x ∂μ) := by
  intro z
  obtain ⟨b, hi, h⟩ := hb (‖z‖ + 2) (by positivity)
  have hz : Integrable (f z) μ := hi.mono' (hm z)
    (Eventually.of_forall fun x ↦ h x z (by linarith))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f)
    (F' := fun w x ↦ deriv (fun t ↦ f t x) w) (bound := b) (closedBall_mem_nhds z one_pos)
    (Eventually.of_forall hm) hz (deriv_measurable hm hd z) ?_ hi
    (Eventually.of_forall fun x w _ ↦ (hd x w).hasDerivAt)).2.differentiableAt
  refine Eventually.of_forall fun x w hw ↦ ?_
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd x).diffContOnCl
    (C := b x) ?_).trans_eq (div_one _)
  intro t ht
  apply h
  rw [mem_sphere, dist_eq_norm] at ht
  rw [mem_closedBall, dist_eq_norm] at hw
  linarith [norm_le_norm_add_norm_sub w t, norm_le_norm_add_norm_sub z w, norm_sub_rev w t,
    norm_sub_rev z w]

/-- If each section of `f` is entire, the integrands are a.e. strongly measurable, and
on every bounded parameter disk they have a common integrable majorant, an integral
identity holding for all real parameters with constant value `c` holds for complex ones. -/
public theorem integral_eq_of_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℂ → X → ℂ} (hm : ∀ z, AEStronglyMeasurable (f z) μ)
    (hd : ∀ x, Differentiable ℂ (fun z ↦ f z x))
    (hb : ∀ R : ℝ, 0 < R → ∃ b : X → ℝ, Integrable b μ ∧ ∀ x z, ‖z‖ ≤ R → ‖f z x‖ ≤ b x)
    {c : ℂ} (he : ∀ t : ℝ, (∫ x, f t x ∂μ) = c) (z : ℂ) : (∫ x, f z x ∂μ) = c := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ofReal_ne_zero.mpr ht
  have ha : AnalyticOnNhd ℂ (fun z ↦ ∫ x, f z x ∂μ) univ :=
    fun w _ ↦ (integral_entire hm hd hb).analyticAt w
  exact congrFun (ha.eq_of_frequently_eq (analyticOnNhd_const (v := c))
    (ht.frequently (Frequently.of_forall he))) z

end FractalUncertainty
