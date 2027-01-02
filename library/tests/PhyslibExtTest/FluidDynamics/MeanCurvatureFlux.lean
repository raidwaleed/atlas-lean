/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.MeanCurvatureFlux
import Mathlib.Tactic.Ring

open MeanCurvatureFlux
open scoped InnerProductSpace

variable {d : ℕ} (hd : 1 ≤ d)

include hd

-- At a flat surface the derivative is the identity, not merely a totalized derivative at zero.
example : HasFDerivAt F (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 := by
  have h := slope_derivative_and_bounds hd 0
  refine h.1.congr_fderiv ?_
  ext1 x
  simp [h.2.1, w]

-- Perpendicular directions attain the upper bound.
example (p x : EuclideanSpace ℝ (Fin d)) (hx : ⟪p, x⟫_ℝ = 0) :
    ⟪x, fderiv ℝ F p x⟫_ℝ = ‖x‖ ^ 2 / w p := by
  rw [(slope_derivative_and_bounds hd p).2.1, hx]
  simp [real_inner_smul_right, div_eq_inv_mul]

-- The direction of the slope attains the lower bound.
example (p : EuclideanSpace ℝ (Fin d)) : ⟪p, fderiv ℝ F p p⟫_ℝ = ‖p‖ ^ 2 / w p ^ 3 := by
  rw [((slope_derivative_and_bounds hd p).2.2.2 p).1, real_inner_self_eq_norm_sq]
  ring
