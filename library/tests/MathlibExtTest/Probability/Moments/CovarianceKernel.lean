/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Moments.CovarianceKernel

/-! # Degenerate laws and directions in the covariance range -/

open MathlibExt MathlibExt.Probability.IsotropicConstant MeasureTheory
open scoped RealInnerProductSpace

-- A point mass has the entire space as its kernel, even away from the origin.
example {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.ker (covarianceMatrix (Measure.dirac x)).toEuclideanLin = ⊤ := by
  obtain ⟨_, _, _, hk, _⟩ := covariance_range_kernel (Measure.dirac x) (integrable_dirac (by simp))
  refine eq_top_iff.mpr fun v _ ↦ (hk v).mpr ?_
  simp

-- The range consists exactly of vectors orthogonal to all almost sure centered relations.
example {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun y ↦ ‖y‖ ^ 2) μ) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ LinearMap.range (covarianceMatrix μ).toEuclideanLin ↔
      ∀ v, (∀ᵐ y ∂μ, ⟪v, y - ∫ x, x ∂μ⟫ = 0) → ⟪v, u⟫ = 0 := by
  obtain ⟨_, _, _, hk, hr⟩ := covariance_range_kernel μ h₂
  rw [hr, Submodule.mem_orthogonal]
  simp only [hk]
