/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.StrictSignPacking
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for strict packing by normalized signs

* $n = 64$, $\gamma = 1/2$: there are $\lfloor e^4 \rfloor = 54$ unit vectors of $\mathbb{R}^{64}$
  with coordinates $\pm 1/8$, pairwise inner products less than $1/2$ in absolute value, and no
  two of them equal or opposite.
* $\gamma = 2$: three copies of one unit vector of $\mathbb{R}^4$ with coordinates $\pm 1/2$ have
  pairwise inner products less than $2$ in absolute value, so for $\gamma > 1$ the vectors may
  repeat.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.StrictSignPackingTests

open Cslib.MachineLearning.Rademacher
open scoped InnerProductSpace

/-- $\lfloor e^4 \rfloor = 54$. -/
private theorem floor_exp_four : ⌊Real.exp ((64 : ℕ) * (1 / 2 : ℝ) ^ 2 / 4)⌋₊ = 54 := by
  have h4 : ((64 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2 / 4 = 4 := by norm_num
  rw [h4, Nat.floor_eq_iff (Real.exp_pos 4).le]
  have he : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [he]
  constructor
  · push_cast
    nlinarith [pow_le_pow_left₀ (by norm_num) h1.le 4]
  · push_cast
    nlinarith [pow_le_pow_left₀ (by positivity) h2.le 4]

/-- $54$ unit vectors of $\mathbb{R}^{64}$ with coordinates $\pm 1/8$, pairwise inner products less
than $1/2$ in absolute value, and no two of them equal or opposite. -/
example : ∃ v : Fin 54 → EuclideanSpace ℝ (Fin 64), (∀ a, ‖v a‖ = 1) ∧
    (∀ a b, a ≠ b → |⟪v a, v b⟫_ℝ| < 1 / 2) ∧
    (∀ a m, v a m = 1 / √64 ∨ v a m = -(1 / √64)) ∧
    (∀ a b, a ≠ b → v a ≠ v b ∧ v a ≠ -v b) := by
  rw [← floor_exp_four]
  obtain ⟨v, h1, h2, h3, h4⟩ := exists_normalized_sign_vectors_abs_inner_lt_floor (n := 64)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨v, h1, h2, h3, h4 (by norm_num)⟩

/-- For $\gamma = 2$ the vectors may repeat: three copies of one vector satisfy the bound. -/
example : ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 4), (∀ a, ‖v a‖ = 1) ∧
    (∀ a m, v a m = 1 / √4 ∨ v a m = -(1 / √4)) ∧
    (∀ a b, a ≠ b → |⟪v a, v b⟫_ℝ| < 2) ∧ v 0 = v 1 := by
  obtain ⟨w, h1, -, h2, -⟩ := exists_normalized_sign_vectors_abs_inner_lt (k := 1) (n := 4)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2) (by simp)
  refine ⟨fun _ => w 0, fun _ => h1 0, fun _ m => h2 0 m, fun a b _ => ?_, rfl⟩
  rw [real_inner_self_eq_norm_sq, h1, one_pow, abs_one]
  norm_num

end CSLibExtTest.MachineLearning.StrictSignPackingTests
