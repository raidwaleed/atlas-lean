/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.TensorProduct.Absorption

/-! # Tests of Hilbert tensor absorption on real square-summable sequences -/

open UniformSpace
open scoped TensorProduct

noncomputable section

private abbrev L2 := lp (fun _ : ℕ => ℝ) 2
private abbrev basis : HilbertBasis ℕ ℝ L2 := default

example :
    basis.tensorSquareEquiv.symm (basis (Nat.pair 1 2)) =
      ((basis 1 ⊗ₜ[ℝ] basis 2 : L2 ⊗[ℝ] L2) : Completion (L2 ⊗[ℝ] L2)) := by
  rw [← HilbertBasis.tensorSquareEquiv_basis basis 1 2, LinearIsometryEquiv.symm_apply_apply]

example : Completion (L2 ⊗[ℝ] L2) ≃ₗᵢ[ℝ] L2 := by
  refine HilbertBasis.infiniteHilbertTensorLpEquiv ?_
  intro h
  let : FiniteDimensional ℝ L2 := h
  let : Finite ℕ := basis.orthonormal.linearIndependent.finite
  exact not_finite ℕ
