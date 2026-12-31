/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.HypercubeGuessingPayoff
import Mathlib.Tactic

/-!
# Payoff for a sequence of hypercube guesses: tests

* With $p = 4$ coordinates, the factor $g_4(x) = 1 - x/4 + x(x - 1)/32$ is $3/4$ for a step of
  distance $x = 1$ and $3/8$ for a step of distance $x = 4$.
* With $p = 4$, every corner $w^\star$ of $\{-1, 1\}^4$ and every admissible sequence of $3$ guesses
  for $K = 5$, the payoff is positive and at most $(25/32)^3$.
-/

open CSLibExt.Algorithms.Lean.MDP.HypercubeGuessingPayoff

example : factor 4 1 = 3 / 4 := by norm_num [factor]

example : factor 4 4 = 3 / 8 := by norm_num [factor]

example (w : Fin 4 → Bool) (s : Fin 3 → Fin 4 → Bool) (hs : IsAdmissible 4 5 s) :
    0 < payoff w s ∧ payoff w s ≤ (25 / 32 : ℝ) ^ 3 := by
  obtain ⟨h0, h1⟩ := payoff_pos_and_le (by norm_num) (w := w) hs
  refine ⟨h0, h1.trans ?_⟩
  split_ifs
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · simp
