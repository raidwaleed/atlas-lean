/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.AffineMMSEGaussian
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Gaussian identification of the affine MMSE estimator: tests -/

public section

namespace MathlibExtTest.Probability.Statistics.LinearModel.AffineMMSEGaussian

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE

/-- Positive test: for a standard normal observation `Y` and `X = 2 Y`, the jointly Gaussian
theorem identifies `E[X | Y]` with the affine predictor and certifies its global MMSE optimality
among all measurable square-integrable functions of `Y`. -/
example :
    let μ := gaussianReal 0 1
    let Y : ℝ → Fin 1 → ℝ := fun y _ ↦ y
    let X : ℝ → Fin 1 → ℝ := fun y _ ↦ 2 * y
    let K := slope μ X Y
    let b₀ := intercept μ X Y
    (condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ] fun y ↦ K *ᵥ Y y + b₀) ∧
    ∀ f : (Fin 1 → ℝ) → (Fin 1 → ℝ), Measurable f → MemLp (f ∘ Y) 2 μ →
      meanSquare μ (affineResidual X Y K b₀) ≤ meanSquare μ (fun y ↦ X y - f (Y y)) := by
  let μ := gaussianReal 0 1
  let Y : ℝ → Fin 1 → ℝ := fun y _ ↦ y
  let X : ℝ → Fin 1 → ℝ := fun y _ ↦ 2 * y
  have hY_meas : Measurable Y := by fun_prop
  have hX_meas : Measurable X := by fun_prop
  have hid2 : MemLp (fun y : ℝ ↦ y) 2 μ := memLp_id_gaussianReal 2
  have hY2 : MemLp Y 2 μ :=
    hid2.norm.mono' hY_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro _; exact le_rfl)
  have hX2 : MemLp X 2 μ :=
    (hid2.const_mul 2).norm.mono' hX_meas.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro _; exact le_rfl)
  have hYY : (crossCovariance μ Y Y).PosDef := by
    have hEq : crossCovariance μ Y Y = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp only [crossCovariance, Y, Matrix.of_apply, Matrix.one_apply_eq,
        covariance_self measurable_id'.aemeasurable]
      change Var[fun ω ↦ ω; gaussianReal 0 1] = 1
      simp [variance_fun_id_gaussianReal]
    rw [hEq]
    exact Matrix.PosDef.one
  have hgauss_id : HasGaussianLaw (id : ℝ → ℝ) μ := IsGaussian.hasGaussianLaw_id
  let Lₗ : ℝ →ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    { toFun := fun y ↦ (fun _ ↦ 2 * y, fun _ ↦ y)
      map_add' := fun a b ↦ by
        ext i
        · simp; ring
        · rfl
      map_smul' := fun c a ↦ by
        ext i
        · simp; ring
        · rfl }
  have hgauss : HasGaussianLaw (fun y : ℝ ↦ (X y, Y y)) μ :=
    hgauss_id.map Lₗ.toContinuousLinearMap
  exact affineMinimumMeanSquareError μ X Y hX_meas hY_meas hX2 hY2 hYY hgauss

/-- Positive test: exact quadratic risk values for `X = Y²` with `Y ~ N(0, 1)`. -/
example :
    (∫ y, (y ^ 2 - (0 * y + 1)) ^ 2 ∂gaussianReal 0 1) = 2 ∧
    (∫ y, (y ^ 2 - (1 * y + 0)) ^ 2 ∂gaussianReal 0 1) = 4 := by
  have h := gaussianSquareAffineCounterexample.1
  constructor
  · have h0 := h 0 1
    dsimp only [id] at h0
    linarith
  · have h1 := h 1 0
    dsimp only [id] at h1
    linarith

/-- Negative test: dropping joint Gaussianity breaks the identification between the best affine
predictor and conditional expectation (`X = Y²` with `Y ~ N(0, 1)`). -/
example :
    ¬ (condExp (MeasurableSpace.comap (id : ℝ → ℝ) inferInstance) (gaussianReal 0 1)
        (fun y : ℝ ↦ y ^ 2) =ᵐ[gaussianReal 0 1] fun _ ↦ (1 : ℝ)) := by
  obtain ⟨_, hce, hne⟩ := gaussianSquareAffineCounterexample
  intro h
  exact hne (hce.symm.trans h)

end MathlibExtTest.Probability.Statistics.LinearModel.AffineMMSEGaussian
