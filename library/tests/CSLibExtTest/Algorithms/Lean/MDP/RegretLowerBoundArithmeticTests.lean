/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Lean.MDP.RegretLowerBoundArithmetic

/-!
# Tests for the arithmetic of the regret lower bound with a given diameter

The examples assume nothing; every hypothesis is proved.

* Some $B\ge2$ satisfies $5B\le10\le B^4$, and $10\le2^{\lceil20/5\rceil}=2^4$.
* The scalar reward inequality for $S=A=10$, $D=1$, $N=80$ and $T=100$.
* The transition case with $10$ states, $10$ actions, $D = 50$, $40$ candidate pairs, $D' = 20$
  and $T = 5000$.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RegretLowerBoundArithmetic

open Cslib.Algorithms.Lean.MarkovDecision.RegretLowerBound

/-- $10$ actions allow at least $2$ shift actions with $5B \le 10 \le B^4$. -/
example : ∃ B, 2 ≤ B ∧ 5 * B ≤ 10 ∧ 10 ≤ B ^ 4 := exists_shiftCount le_rfl

/-- With $S=A=10$, $B=2$ and $D=20$, the power inequality is $10\le2^4$. -/
example : 10 ≤ 2 ^ ((20 + 4) / 5) := le_pow_of_pow_twenty_le (A := 10) (by norm_num) le_rfl
  (by norm_num)

/-- The scalar reward inequality at $S=A=10$, $D=1$, $N=80$ and $T=100$. -/
example : 3 / 200 * √((1 : ℝ) * 10 * 10 * 100) ≤
    √((80 : ℝ) / 100) / 4 *
      (100 - (100 + 100 * √(6 * (√((80 : ℝ) / 100) / 4) ^ 2 * 80 * 100 / 2)) / 80) :=
  le_rewardNeedleBound (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num)

/-- The transition case with $10$ states, $10$ actions, $D = 50$, $40$ candidate pairs, $D' = 20$
and $T = 5000$. -/
example :
    3 / 200 * √((50 : ℝ) * 10 * 10 * 5000) ≤
      5000 * ((1 / 20 + 9 / 20 * √((40 : ℝ) / (5000 * 20))) /
          (1 / 20 + (1 / 20 + 9 / 20 * √((40 : ℝ) / (5000 * 20))))) -
        (1 / 20 * 5000 + (1 / 20 + 9 / 20 * √((40 : ℝ) / (5000 * 20)) - 1 / 20) *
          (((1 / 20 * 5000 + 1) / (2 * (1 / 20)) + 5000 *
            √((1 / 20 + 9 / 20 * √((40 : ℝ) / (5000 * 20)) - 1 / 20) ^ 2 /
                ((1 / 20 + 9 / 20 * √((40 : ℝ) / (5000 * 20))) *
                  (1 - (1 / 20 + 9 / 20 * √((40 : ℝ) / (5000 * 20))))) *
              40 * ((1 / 20 * 5000 + 1) / (2 * (1 / 20))) / 2)) / 40) + 1) / (2 * (1 / 20)) :=
  le_transitionNeedleBound (S := 10) (A := 10) (D := 50) (N := 40) (Dp := 20) (T := 5000)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) rfl rfl

end CSLibExtTest.Algorithms.Lean.MDP.RegretLowerBoundArithmetic
