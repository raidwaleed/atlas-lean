/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local square averages

A positive unit-mass kernel bounds the square of a local average by the average of the
squares. We keep the latter as a pointwise majorant with a known integral.
-/

open MeasureTheory ContinuousLinearMap Filter Set Metric
open scoped ContDiff Convolution

namespace FractalUncertainty

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [HasContDiffBump X] {μ : Measure X}
  [μ.IsAddHaarMeasure] {F : Type} [NormedAddCommGroup F]

/-- Averaging against a normalized smooth bump centered at zero. -/
@[expose] public noncomputable def localMean [NormedSpace ℝ F] (μ : Measure X)
    (k : ContDiffBump (0 : X)) (f : X → F) : X → F := k.normed μ ⋆[lsmul ℝ ℝ, μ] f

/-- The corresponding average of the squared norm. -/
@[expose] public noncomputable def squareMean (μ : Measure X) (k : ContDiffBump (0 : X))
    (f : X → F) : X → ℝ := localMean μ k (fun y ↦ ‖f y‖ ^ 2)

variable (k : ContDiffBump (0 : X)) {f : X → F}

section Mean

variable [NormedSpace ℝ F]

/-- A local mean may be written with the variable in the function being averaged. -/
public lemma localMean_eq (f : X → F) (x : X) :
    localMean μ k f x = ∫ y, k.normed μ (x - y) • f y ∂μ := by
  simp only [localMean, convolution_eq_swap, lsmul_apply]

/-- Smoothing a locally integrable function by a normalized bump gives a smooth function. -/
public lemma localMean_smooth (hf : LocallyIntegrable f μ) : ContDiff ℝ ∞ (localMean μ k f) :=
  k.hasCompactSupport_normed.contDiff_convolution_left _ k.contDiff_normed hf

/-- The kernel times a locally integrable function is integrable at every center. -/
public lemma localMean_integrable (hf : LocallyIntegrable f μ) (x : X) :
    Integrable (fun y ↦ k.normed μ (x - y) • f y) μ :=
  (k.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
    k.continuous_normed hf x).integrable_swap

end Mean

/-- Local square averages of a square-integrable function are integrable. -/
public lemma squareMean_integrable (hf : MemLp f 2 μ) : Integrable (squareMean μ k f) μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  exact k.integrable_normed.integrable_convolution (lsmul ℝ ℝ) hi

/-- For an `L²` function, local square averaging preserves the integral of its squared norm. -/
public lemma integral_squareMean (hf : MemLp f 2 μ) :
    ∫ x, squareMean μ k f x ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [squareMean, localMean, integral_convolution _ k.integrable_normed hi,
    k.integral_normed, lsmul_apply, one_smul]

/-- The norm of the local average is bounded by the local average of norms. -/
public lemma norm_localMean_le [NormedSpace ℝ F] (f : X → F) (x : X) :
    ‖localMean μ k f x‖ ≤ localMean μ k (fun y ↦ ‖f y‖) x := by
  rw [localMean_eq, localMean_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (k.nonneg_normed _), smul_eq_mul])

/-- For an `L²` function, squaring the local average of its norm gives at most the local
average of the squared norm. -/
public lemma localMean_norm_sq_le (hf : MemLp f 2 μ) (x : X) :
    (localMean μ k (fun y ↦ ‖f y‖) x) ^ 2 ≤ squareMean μ k f x := by
  let m := localMean μ k (fun y ↦ ‖f y‖) x
  let w := fun y ↦ k.normed μ (x - y)
  have hi : Integrable w μ := k.integrable_normed.comp_sub_left x
  have hw : ∫ y, w y ∂μ = 1 := (integral_sub_left_eq_self _ _ _).trans k.integral_normed
  have hf' := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have h₂ : Integrable (fun y ↦ w y * ‖f y‖ ^ 2) μ :=
    localMean_integrable k hf'.locallyIntegrable x
  have h₁ : Integrable (fun y ↦ w y * ‖f y‖) μ :=
    localMean_integrable k (hf.norm.locallyIntegrable (by norm_num)) x
  have hle : (∫ y, 2 * m * (w y * ‖f y‖) ∂μ) ≤
      ∫ y, w y * ‖f y‖ ^ 2 + m ^ 2 * w y ∂μ := by
    refine integral_mono (h₁.const_mul _) (h₂.add (hi.const_mul _)) fun y ↦ ?_
    have hp : 0 ≤ w y := k.nonneg_normed _
    dsimp only [Pi.add_apply]
    linarith [mul_nonneg hp (sq_nonneg (‖f y‖ - m))]
  rw [integral_const_mul, integral_add h₂ (hi.const_mul _), integral_const_mul, hw,
    show (∫ y, w y * ‖f y‖ ∂μ) = m from (localMean_eq k _ x).symm] at hle
  change m ^ 2 ≤ _
  rw [squareMean, localMean_eq]
  change m ^ 2 ≤ ∫ y, w y * ‖f y‖ ^ 2 ∂μ
  linarith

end FractalUncertainty
