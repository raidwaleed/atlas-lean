/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.EpochCountSquareRoot

/-!
# Tests for the number of epochs

* With no exploitation round, $T \ge 1$ rounds need $T$ epochs.
* For $c = Q = 1$ the length of epoch $4$ is $\lfloor \sqrt 4 \rfloor = 2$.
* For $c = Q = 1$ and $T = 8$ the bound reads $L_8 \le \lceil (3/2)^{2/3} \cdot 4 \rceil$.

Each example states its assumptions in its docstring.
-/

namespace CSLibExtTest.MachineLearning.Bandit.EpochCountSquareRoot

open Cslib.MachineLearning.Bandit.ContextualBandit Finset

/-- For a horizon $T \ge 1$ and lengths that are all $0$, the epoch count is $T$: each epoch is a
single round. -/
example (T : ℕ) (hT : 1 ≤ T) : epochCount (fun _ => 0) T = T := by
  refine le_antisymm (epochCount_le (by omega) (by simp)) ?_
  have h := (le_sum_epochCount (fun _ => 0) T).2
  simpa using h

/-- For $c = Q = 1$, the square-root length of epoch $4$ is $\lfloor \sqrt 4 \rfloor = 2$. -/
example : sqrtCount 1 1 4 = 2 := by
  have h : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [sqrtCount, h]

/-- For $c = Q = 1$ and the horizon $T = 8$, where $8^{2/3} = 4$, the epoch count is at most
$\lceil (3/2)^{2/3} \cdot 4 \rceil$. -/
example : (epochCount (sqrtCount 1 1) 8 : ℝ) ≤
    ⌈(3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * 4⌉₊ := by
  have h8 : ((8 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
    rw [show ((8 : ℕ) : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h := (epochCount_sqrtCount_le (c := 1) (Q := 1) one_pos one_pos (T := 8) (by norm_num)).1
  rw [h8] at h
  simpa using h

end CSLibExtTest.MachineLearning.Bandit.EpochCountSquareRoot
