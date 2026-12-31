/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.SquareRootRadius
import Mathlib.Tactic.NormNum

/-!
# Tests for radius selection

* For $A = s = 1$ and $C = 0$, the equation $\sqrt r = r$ has the nonnegative solutions $0$ and
  $1$; the largest is $1 = s^2A^2$, so the upper bound $s^2A^2 + 2sC$ is attained.
* For $A = s = 1$ and $C = 2$, the largest nonnegative solution of $\sqrt r + 2 = r$ is $4$, between
  $1/2$ and $5$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.SquareRootRadiusTests

open CSLibExt.MachineLearning.GeneralizationBounds

/-- For $A = s = 1$ and $C = 0$, the largest nonnegative solution of $\sqrt r = r$ is $1$, and $0$
is also a solution. -/
example : IsGreatest {r : ℝ | 0 ≤ r ∧ 1 * √r + 0 = r / 1} 1 ∧
    (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ 1 * √r + 0 = r / 1} := by
  have h := isGreatest_sqrt_root (A := 1) (C := 0) (s := 1) one_pos le_rfl one_pos
  have e : ((1 * 1 + √((1 : ℝ) ^ 2 * 1 ^ 2 + 4 * 1 * 0)) / 2) ^ 2 = 1 := by norm_num
  rw [e] at h
  exact ⟨h, by norm_num⟩

/-- For $A = s = 1$ and $C = 2$, the largest nonnegative solution of $\sqrt r + 2 = r$ is $4$,
between the bounds $s^2A^2/2 = 1/2$ and $s^2A^2 + 2sC = 5$. -/
example : IsGreatest {r : ℝ | 0 ≤ r ∧ 1 * √r + 2 = r / 1} 4 ∧ (1 : ℝ) / 2 ≤ 4 ∧ (4 : ℝ) ≤ 5 := by
  have h := isGreatest_sqrt_root (A := 1) (C := 2) (s := 1) one_pos (by norm_num) one_pos
  have h9 : √((1 : ℝ) ^ 2 * 1 ^ 2 + 4 * 1 * 2) = 3 := by
    rw [show (1 : ℝ) ^ 2 * 1 ^ 2 + 4 * 1 * 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e : ((1 * 1 + √((1 : ℝ) ^ 2 * 1 ^ 2 + 4 * 1 * 2)) / 2) ^ 2 = 4 := by
    rw [h9]
    norm_num
  rw [e] at h
  exact ⟨h, by norm_num, by norm_num⟩

end CSLibExtTest.MachineLearning.GeneralizationBounds.SquareRootRadiusTests
