/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.PeriodicPrimitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for periodic primitives and vanishing mean

* For every natural number `n` and every vector `v` of `EuclideanSpace ℝ (Fin n)`, there is a
  differentiable `2π`-periodic `u` with derivative `sin t • v` at every real `t`.
* No differentiable `2π`-periodic `u : ℝ → EuclideanSpace ℝ (Fin 1)` has derivative
  `EuclideanSpace.single 0 1` at every real `t`.
-/

open Function Real MathlibExt.Analysis.ODE

example {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n), Differentiable ℝ u ∧ Periodic u (2 * π) ∧
      ∀ t, HasDerivAt u (sin t • v) t := by
  refine (exists_periodic_hasDerivAt_iff (h := fun t ↦ sin t • v)
    (contDiff_sin.smul contDiff_const) (fun t ↦ by simp [sin_add_two_pi])).2 ?_
  rw [intervalIntegral.integral_smul_const, integral_sin]
  simp

example : ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin 1), Differentiable ℝ u ∧ Periodic u (2 * π) ∧
    ∀ t, HasDerivAt u (EuclideanSpace.single 0 1) t := by
  rw [exists_periodic_hasDerivAt_iff (h := fun _ ↦ EuclideanSpace.single 0 1) contDiff_const
    (fun _ ↦ rfl), intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]
  simp
