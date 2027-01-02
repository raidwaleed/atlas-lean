/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AdjointRightInverse

open MathlibExt

-- Scaling by a positive real attains the reciprocal bound.
example (c : ℝ) (hc : 0 < c) :
    ∃ R : ℝ →ₗ[ℝ] ℝ, ∀ u, c * R u = u ∧ ‖R u‖ ≤ ‖u‖ / c := by
  let S : ℝ →ₗ[ℝ] ℝ := c • LinearMap.id
  have h (u : ℝ) : c * ‖u‖ ≤ ‖S.adjoint u‖ := by
    simp [S, norm_mul, Real.norm_eq_abs, abs_of_pos hc]
  obtain ⟨B, _, _, hR⟩ := right_inverse_of_adjoint_lower S c hc h
  exact ⟨S.adjoint.comp B, hR⟩
