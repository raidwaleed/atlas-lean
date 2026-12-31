/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.FactorialTail
import Mathlib.Tactic.NormNum

/-! # Tests for the shifted factorial tail at zero and on the unit disk -/

open MathlibExt
open scoped Nat

-- On the radius-zero disk the index-zero term survives.
example (m : ℕ) :
    IsGreatest ((fun z : ℂ ↦ ‖∑' j : ℕ, z ^ j / ((j + m)! : ℂ)‖) '' {z | ‖z‖ ≤ 0})
      (1 / (m ! : ℝ)) := by
  have h : (∑' j : ℕ, (0 : ℝ) ^ j / ((j + m)! : ℝ)) = 1 / (m ! : ℝ) := by
    rw [tsum_eq_single 0 (fun j hj ↦ by simp [zero_pow hj]), pow_zero, zero_add]
  simpa only [zero_add, h] using (factorial_tail_disk_max m 0 0 le_rfl).2.2.1

-- Every strictly later tail has maximum zero there.
example (m N : ℕ) :
    (∑' j : ℕ, (0 : ℝ) ^ (N + 1 + j) / ((N + 1 + j + m)! : ℝ)) = 0 := by
  apply le_antisymm
  · simpa only [zero_pow (Nat.succ_ne_zero N), zero_mul, zero_div] using
      (factorial_tail_disk_max m (N + 1) 0 le_rfl).2.2.2.2
  · exact tsum_nonneg fun _ ↦ div_nonneg (pow_nonneg le_rfl _) (Nat.cast_nonneg _)

-- With shift two and starting index one, the bound uses 3!.
example {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∑' j : ℕ, z ^ (1 + j) / ((1 + j + 2)! : ℂ)‖ ≤ Real.exp 1 / 6 := by
  obtain ⟨_, _, hmax, _, hle⟩ := factorial_tail_disk_max 2 1 1 zero_le_one
  refine le_trans (hmax.2 ⟨z, hz, rfl⟩) ?_
  norm_num [Nat.factorial] at hle ⊢
  exact hle
