/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LaplaceTransform.DrivenOscillator
import MathlibExt.Analysis.LaplaceTransform.BasicProperties

/-! # Checks at the initial time and in the open convergence half-plane -/

open Set DrivenOscillator

-- A zero bound forces zero response on the ray, regardless of values at negative times.
example (f : ℝ → ℂ) (hf : EqOn f 0 (Ici 0)) : ∃ x, Solves 1 f x ∧ EqOn x 0 (Ici 0) := by
  have hc : ContinuousOn f (Ici 0) := continuousOn_const.congr fun _ ht => hf ht
  obtain ⟨x, hx, _, hsin, _⟩ := exists_unique_solution_and_bound 1 0 0 f one_pos le_rfl le_rfl
    hc (fun t ht => by simp [hf ht])
  refine ⟨x, hx, fun t ht => ?_⟩
  rw [hsin t ht]
  have hz : (∫ u in (0 : ℝ)..t, (Real.sin (1 * (t - u)) : ℂ) * f u) =
      ∫ _ in (0 : ℝ)..t, (0 : ℂ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro u hu
    simp [hf hu.1]
  rw [hz]
  simp

-- The unit step has transform 1 at s = 1. For unit frequency the response has transform 1/2.
example : ∃ x, Solves 1 (fun _ => 1) x ∧ iteratedDerivWithin 2 x (Ici 0) 0 = 1 ∧
    LaplaceConvergent x 1 ∧ laplace x 1 = 1 / 2 ∧ ¬ (0 : ℝ) < Complex.I.re := by
  have h : ∀ t ≥ 0, ‖(1 : ℂ)‖ ≤ 1 * Real.exp (0 * t) := by simp
  obtain ⟨x, hx, _⟩ := exists_unique_solution_and_bound 1 1 0 (fun _ => 1) one_pos
    zero_le_one le_rfl continuousOn_const h
  obtain ⟨transforms, roots, outside⟩ := laplace_solution_half_plane 1 1 0 _ x one_pos
    zero_le_one le_rfl continuousOn_const h hx
  obtain ⟨conv, _, _, _, value⟩ := transforms 1 (by simp)
  refine ⟨x, hx, ?_, conv, ?_, (outside _ ((roots _).mpr (.inl (by simp)))).2⟩
  · simpa [hx.2.1] using hx.2.2.2 0 self_mem_Ici
  · rw [value, (hasLaplace_one (s := 1) (by simp)).2]
    norm_num
