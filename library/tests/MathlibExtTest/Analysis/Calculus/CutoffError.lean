/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.CutoffError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the weighted cutoff estimate -/

open MathlibExt

-- An exact approximant with a cutoff ramp at the left and a nonconstant weight.
example : (∫ x in (0 : ℝ)..4, ‖(1 : ℂ) - (min 1 (2 * x) : ℝ)‖ ^ 2 * (1 + x)) ≤ 5 := by
  have h := integral_cutoff_approximation_bound 0 4 (1 / 4) 5 1 0 (fun x ↦ 1 + x)
    (fun x ↦ min 1 (2 * x)) (fun _ ↦ 1) (fun _ ↦ 1) (by norm_num) (by norm_num)
    (by norm_num) (by fun_prop) (by fun_prop) continuousOn_const continuousOn_const
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2], by simp, by simp,
      le_min zero_le_one (by linarith [hx.1]), min_le_left _ _⟩)
    (fun x hx ↦ min_eq_left (by linarith [hx.1]))
  norm_num at h ⊢
  exact h

-- Only f is bounded by M = 0, not the approximant P = i.
example (χ : ℝ → ℝ) (hc : ContinuousOn χ (Set.Icc 0 5))
    (hrange : ∀ x ∈ Set.Icc 0 5, χ x ∈ Set.Icc 0 1)
    (hcore : ∀ x ∈ Set.Icc 2 3, χ x = 1) :
    (∫ x in (0 : ℝ)..5, ‖(χ x : ℂ) * Complex.I‖ ^ 2) ≤ 5 := by
  have h := integral_cutoff_approximation_bound 0 5 1 1 0 1 (fun _ ↦ 1) χ
    (fun _ ↦ 0) (fun _ ↦ Complex.I) (by norm_num) (by norm_num) (by norm_num)
    continuousOn_const hc continuousOn_const continuousOn_const
    (fun x hx ↦ ⟨zero_lt_one, le_rfl, by simp, by simp, hrange x hx⟩)
    (by norm_num at hcore ⊢; exact hcore)
  norm_num at h ⊢
  exact h
