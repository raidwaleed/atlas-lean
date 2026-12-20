/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SeparatedRMinusCycleCount

/-! # Tests for bounded cycle lengths, separated points and fixed cycle count -/

open MetaMathlibExt PowerSeries

-- When every cycle is a marked singleton, including the empty case, the derivative is one.
example (x : ℚ) (s : ℕ) (L : PowerSeries ℚ) (hL0 : constantCoeff L = 0)
    (hL : subst L (exp ℚ) = permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 1) x 1) :
    (derivative (R := ℚ))^[s] (permExcedanceCycleEGF (fun n σ =>
      (IsRMinusAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
        cycleQuotientCount σ = s) x 1) = 1 := by
  simpa using rMinusAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative
    x 1 s s le_rfl le_rfl L hL0 hL

-- At weight two, two marked cycles and one unmarked cycle of an involution.
example : (derivative (R := ℚ))^[2] (permExcedanceCycleEGF (fun n σ =>
    (IsRMinusAssociatedCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 2 n σ) ∧
      cycleQuotientCount σ = 3) 2 1) = (1 + 2 * X) ^ 2 * (X + X ^ 2) := by
  have hL : subst (X + X ^ 2) (exp ℚ) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 1 := by
    have h := rMinusAssociatedPermEGF_eq_exp (2 : ℚ) 2 (by decide)
    norm_num [excedanceCount, Nat.factorial, smul_eq_mul] at h
    rw [← map_mul] at h
    norm_num at h
    exact h.symm
  have h := rMinusAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative
    (2 : ℚ) 2 2 3 (by decide) (by decide) (X + X ^ 2) (by simp) hL
  norm_num [excedanceCount, Nat.factorial, smul_eq_mul] at h
  exact h
