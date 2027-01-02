/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Pow
import MathlibExt.Analysis.Complex.PositiveRayOrder

/-! # Bounds with no restrictions outside the unit disc -/

open MathlibExt Set Metric

-- The zero germ need not be globally zero.
example (F : ℂ → ℂ) (hF : EqOn F (fun _ => 0) (ball 0 1)) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ z : ℂ, ‖z‖ < ρ → ‖F z‖ ≤ C * ‖z‖ ^ 3 := by
  refine analytic_bound_of_real_ray 3 F 1 1 1 (by decide) one_pos
    ((differentiableOn_const _).congr hF) one_pos one_pos ?_
  intro h hh
  have hm : (h : ℂ) ∈ ball 0 1 := by
    simpa [mem_ball_zero_iff, Real.norm_of_nonneg hh.1.le] using hh.2
  exact ⟨hm, by rw [hF hm, norm_zero]; exact mul_nonneg one_pos.le (pow_nonneg hh.1.le _)⟩

-- The order of vanishing can exceed the order supplied on the ray.
example : ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ z : ℂ, ‖z‖ < ρ → ‖z ^ 3‖ ≤ C * ‖z‖ ^ 2 := by
  refine analytic_bound_of_real_ray 2 (fun z => z ^ 3) 1 1 1 (by decide) one_pos
    (differentiableOn_id.pow 3) one_pos one_pos ?_
  intro h hh
  simpa [mem_ball_zero_iff, norm_pow, Real.norm_of_nonneg hh.1.le] using
    And.intro hh.2 (pow_le_pow_of_le_one hh.1.le hh.2.le (by decide : 2 ≤ 3))
