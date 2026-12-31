/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.RadialFundamental

/-!
# Tests for the gradient of the free-space kernel
-/

open MathlibExt MeasureTheory

/-- At the negative unit vector in one dimension, the gradient points to the right. -/
example :
    let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
    HasGradientAt (fun x ↦ -‖x‖ / 2) ((-1 / 2 : ℝ) • z) z := by
  intro z
  have hz : ‖z‖ = 1 := by simp [z, EuclideanSpace.single]
  have hne := norm_ne_zero_iff.mp (hz ▸ one_ne_zero : ‖z‖ ≠ 0)
  simpa [hz] using gradient_laplacian_free_kernel 1 2 le_rfl (by norm_num) (by simp) (by simp) z hne

/-- The logarithmic kernel has the inverse-square coefficient in dimension two. -/
example (z : EuclideanSpace ℝ (Fin 2)) (hz : z ≠ 0) :
    HasGradientAt (fun x ↦ -Real.log ‖x‖ / (2 * Real.pi))
      ((-1 / (2 * Real.pi * ‖z‖ ^ 2)) • z) z := by
  exact gradient_laplacian_free_kernel 2 (2 * Real.pi) (by decide) (by positivity)
    (by simp) (by simp) z hz

/-- In three dimensions the reciprocal-radius kernel has an inverse-cube coefficient. -/
example (z : EuclideanSpace ℝ (Fin 3)) (hz : z ≠ 0) :
    let s := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ
    gradient (fun x ↦ ‖x‖⁻¹ / s) z = (-1 / (s * ‖z‖ ^ 3)) • z := by
  intro s
  simpa only [ite_eq_right (show (3 : ℕ) ≠ 1 by decide), ite_eq_right (show (3 : ℕ) ≠ 2 by decide),
    show (2 : ℤ) - (3 : ℕ) = -1 by norm_num, zpow_neg_one,
    show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num, one_mul] using
    gradient_laplacian_free_kernel_eq 3 (by decide) z hz
