/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.QuasiPowerExpansion
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum

/-! # Tests for the cubic error bound on an open disc -/

open MathlibExt Metric

-- A zero bound makes the quadratic expansion exact, even at a zero increment.
example (f : ℂ → ℂ) (c w : ℂ) (r : ℝ) (hw : ‖w‖ < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hb : ∀ z ∈ ball c r, iteratedDeriv 3 f z = 0) :
    f (c + w) - f c - deriv f c * w = iteratedDeriv 2 f c / 2 * w ^ 2 := by
  have H := norm_holomorphic_quadratic_remainder f c w r 0 hw hf fun z hz => by simp [hb z hz]
  simpa only [zero_div, zero_mul, norm_le_zero_iff, sub_eq_zero] using H

-- For the cubic centered at zero the two sides are equal for every increment in the disc.
example (w : ℂ) (hw : ‖w‖ < 2) : ‖w ^ 3‖ = (6 : ℝ) / 6 * ‖w‖ ^ 3 := by
  refine le_antisymm ?_ (by simp [norm_pow])
  have H := norm_holomorphic_quadratic_remainder_on_disc (fun z => z ^ 3) 0 2 6
    (by norm_num) (by norm_num) (differentiable_pow 3).differentiableOn
    (fun z _ => by norm_num [iteratedDeriv_pow, Nat.descFactorial]) w hw
  have h₁ : deriv (fun z : ℂ => z ^ 3) 0 = 0 := by norm_num [deriv_pow_field]
  have h₂ : iteratedDeriv 2 (fun z : ℂ => z ^ 3) 0 = 0 := by norm_num [iteratedDeriv_fun_pow_zero]
  simpa only [zero_add, zero_pow (by decide : 3 ≠ 0), h₁, h₂, zero_div, zero_mul, sub_zero] using H
