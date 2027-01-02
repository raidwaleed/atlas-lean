/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Robustness.ScoreGapGradientBound
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the fixed-ball gradient bound for a competing score -/

open scoped ENNReal
open Cslib.MachineLearning.Robustness

-- One coordinate, the identity score against the zero score, `p = ∞` and `q = 1`: from `x = 1`,
-- the point `z = -1` of the ball of radius 2 where the zero score wins bounds the margin `1` by
-- the distance `2` times the gradient gap at a maximizer.
example : ∃ u₀ : Fin 1 → ℝ, (1 : ℝ) ≤ 2 * ‖WithLp.toLp (1 : ℝ≥0∞)
    (fun i ↦ fderiv ℝ (fun u : Fin 1 → ℝ ↦ u 0) u₀ (Pi.single i 1))‖ := by
  let f : Fin 2 → (Fin 1 → ℝ) → ℝ := ![fun u ↦ u 0, fun _ ↦ 0]
  have hf : ∀ k, ContDiff ℝ 1 (f k) := by
    intro k
    fin_cases k
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff
    · exact contDiff_const
  have hc : ∀ k, k ≠ 0 → f k (fun _ ↦ 1) < f 0 (fun _ ↦ 1) := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · simp [f]
  obtain ⟨⟨u₀, hu₀, hmax⟩, hbound⟩ := score_gap_le_norm_mul_max_grad (d := 1) (K := 2) le_rfl
    le_rfl (p := ∞) (q := 1) (by simp) (by simp) f hf (fun _ ↦ 1) two_pos 0 hc 1 (by decide)
  have hnorm : ‖WithLp.toLp ∞ ((fun _ ↦ (-1 : ℝ)) - fun _ ↦ 1 : Fin 1 → ℝ)‖ = 2 := by
    rw [PiLp.norm_eq_ciSup]
    norm_num
  have hz : (fun _ ↦ (-1 : ℝ)) ∈ {u : Fin 1 → ℝ | ‖WithLp.toLp ∞ (u - fun _ ↦ 1)‖ ≤ 2} := by
    show ‖WithLp.toLp ∞ ((fun _ ↦ (-1 : ℝ)) - fun _ ↦ 1 : Fin 1 → ℝ)‖ ≤ 2
    rw [hnorm]
  have h := hbound (fun _ ↦ -1) hz (by simp [f]) u₀ hu₀ hmax
  rw [hnorm] at h
  refine ⟨u₀, ?_⟩
  simpa [f, ← Pi.zero_def, WithLp.toLp_zero, sub_zero] using h
