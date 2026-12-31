/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.PerronIntegral
import Mathlib.Tactic.Ring

/-! # Tests of the times in Perron's integral estimate -/

open Real MathlibExt

/-- Index zero is still a positive time, not a degenerate integration interval. -/
example :
    let t := exp (11 * π / 6)
    let u := exp (-2 * π / 3)
    t * (1 - u) * exp (t * u / 2) < ∫ s in (0 : ℝ)..t, exp (-(s * sin (log s))) := by
  apply perron_integral_lower_of_log_eq (exp_pos _) 0
  rw [log_exp, Nat.cast_zero]
  ring

/-- At the first positive index the upper endpoint is `exp (23π/6)`. -/
example :
    let t := exp (23 * π / 6)
    let u := exp (-2 * π / 3)
    t * (1 - u) * exp (t * u / 2) < ∫ s in (0 : ℝ)..t, exp (-(s * sin (log s))) := by
  have h := perron_accumulated_integral_lower 1 Nat.one_pos
  have he : (2 * ((1 : ℕ) : ℝ) + 11 / 6) * π = 23 * π / 6 := by rw [Nat.cast_one]; ring
  simpa only [he] using h

/-- Substituting time zero instead would make both sides zero, so strictness fails. -/
example : ¬ ((0 : ℝ) * (1 - exp (-2 * π / 3)) * exp (0 * exp (-2 * π / 3) / 2) <
    ∫ s in (0 : ℝ)..0, exp (-(s * sin (log s)))) := by
  simp
