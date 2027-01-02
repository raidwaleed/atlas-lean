/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.UniformRoe

/-!
# Uniform Roe algebra tests

Check the point-basis normalization of the identity operator and the inherited
norm and algebra structure of the closure.
-/

open MathlibExt.Analysis.CStarAlgebra

example : uniformRoeCoefficient (1 : UniformRoeL2 ℝ →L[ℂ] UniformRoeL2 ℝ) 0 0 = 1 := by
  rw [uniformRoeCoefficient_eq_apply]
  change uniformRoeDelta (0 : ℝ) 0 = 1
  simp [uniformRoeDelta]

example : uniformRoeCoefficient (1 : UniformRoeL2 ℝ →L[ℂ] UniformRoeL2 ℝ) 0 1 = 0 := by
  rw [uniformRoeCoefficient_eq_apply]
  change uniformRoeDelta (1 : ℝ) 0 = 0
  simp [uniformRoeDelta]

noncomputable example : CStarAlgebra (UniformRoeAlgebra ℝ) := inferInstance

example (T : finitePropagationSubalgebra ℝ) : ‖finitePropagationToUniformRoe ℝ T‖ = ‖T‖ := rfl
