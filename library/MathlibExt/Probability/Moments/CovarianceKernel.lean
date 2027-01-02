/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.IsotropicConstant
import MathlibExt.Probability.Distributions.GaussianCharFunCharacterization

/-!
# Kernel and range of a covariance matrix

`MathlibExt.covariance_range_kernel` identifies the null directions of the covariance matrix
with the almost sure linear relations on the centered vector.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace MathlibExt

open Probability.IsotropicConstant

/-- **Kernel and range of a covariance matrix.** Let `μ` be a probability measure on real
Euclidean `n`-space with finite second moment, `m` its mean, and `C` its covariance matrix.
For every `v`, the quadratic form `vᵀ C v` is the integral of `⟪v, y - m⟫ ^ 2`. The matrix is
symmetric and positive semidefinite. A vector `v` belongs to the kernel exactly when
`⟪v, y - m⟫ = 0` for `μ`-almost every `y`. The range is the orthogonal complement of the kernel. -/
public theorem covariance_range_kernel {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (h₂ : Integrable (fun y ↦ ‖y‖ ^ 2) μ) :
    let m := ∫ y, y ∂μ
    let C := covarianceMatrix μ
    (∀ v : EuclideanSpace ℝ (Fin n), v ⬝ᵥ C *ᵥ v = ∫ y, ⟪v, y - m⟫ ^ 2 ∂μ) ∧
      C.IsSymm ∧ C.PosSemidef ∧
      (∀ v, v ∈ LinearMap.ker C.toEuclideanLin ↔ ∀ᵐ y ∂μ, ⟪v, y - m⟫ = 0) ∧
      LinearMap.range C.toEuclideanLin = (LinearMap.ker C.toEuclideanLin)ᗮ := by
  intro m C
  have h : MemLp id 2 μ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr h₂
  have hC : C.PosSemidef := CDIS.covMatrix_posSemidef (CDIS.memLp_two_coord h)
  have hform (v : EuclideanSpace ℝ (Fin n)) : v ⬝ᵥ C *ᵥ v = ∫ y, ⟪v, y - m⟫ ^ 2 ∂μ := by
    calc
      _ = covarianceBilin μ v v := (CDIS.covarianceBilin_self_eq_covMatrix h v).symm
      _ = _ := by simp only [covarianceBilin_apply h, sq, id_eq, m]
  refine ⟨hform, hC.isHermitian.isSymm, hC, ?_, ?_⟩
  · intro v
    have hint : Integrable (fun y ↦ ⟪v, y - m⟫ ^ 2) μ :=
      ((h.sub (memLp_const m)).const_inner (𝕜 := ℝ) v).integrable_sq
    rw [LinearMap.mem_ker, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.toLp_eq_zero,
      ← hC.dotProduct_mulVec_zero_iff, star_trivial, hform,
      integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
    simp [Filter.EventuallyEq]
  · rw [LinearMap.orthogonal_ker, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hC.isHermitian.eq]

end MathlibExt
