/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MixedIntegerLinearProgramming.IndicatorInequality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Tests of the big-M row for an indicator inequality.

* On `X = [0, 3] ⊆ ℝ¹` with `a = 1`, `b = 1` and `M = 2`, the point `x = 3` with `z = 0`
  satisfies the row `a x ≤ b + M (1 - z)`, as the theorem gives from the vacuous implication.
* In dimension zero the dot product is `0`, so with `b = M = 0` and `z = 1` both sides hold.
* Without the bound `a y - b ≤ M` on `X` the equivalence fails: for `a = 1`, `b = M = 0`,
  `x = 1` and `z = 0` the implication holds and the row `1 ≤ 0` does not.
-/

open Matrix MathlibExt.Geometry.MixedIntegerLinearProgram

-- The row holds at `x = 3`, `z = 0` on `[0, 3]` with `a = 1`, `b = 1`, `M = 2`.
example : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 ↦ (3 : ℝ)) ≤ 1 + 2 * (1 - 0) := by
  refine (indicator_iff_bigM_row (X := {y | 0 ≤ y 0 ∧ y 0 ≤ 3}) (M := 2) ?_ ?_
    (Or.inl rfl)).mp (fun h ↦ absurd h zero_ne_one)
  · intro y hy
    simp only [dotProduct, Fin.sum_univ_one, one_mul]
    linarith [hy.2]
  · norm_num

-- In dimension zero, with `b = M = 0` and `z = 1`, both sides are `0 ≤ 0`.
example : ((1 : ℝ) = 1 → (0 : Fin 0 → ℝ) ⬝ᵥ 0 ≤ 0) ↔ (0 : Fin 0 → ℝ) ⬝ᵥ 0 ≤ 0 + 0 * (1 - 1) :=
  indicator_iff_bigM_row (X := Set.univ) (fun y _ ↦ by simp) (Set.mem_univ _) (Or.inr rfl)

-- The bound on `X` cannot be dropped: the implication holds, the row does not.
example : ((0 : ℝ) = 1 → (fun _ ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) ≤ 0) ∧
    ¬ (fun _ ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) ≤ 0 + 0 * (1 - 0) := by
  refine ⟨fun h ↦ absurd h zero_ne_one, ?_⟩
  norm_num [dotProduct]
