/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.StochasticApproximation.UndiscountedQMap

/-!
# Tests for the undiscounted Q-learning map

* The summary vanishes at the absorbing state. The example assumes a set of states with
  decidable equality.
* When the absorbing state is reached at once from every pair, the map is the mean cost. The
  example assumes a finite set of states and $p(s, a, s') = 0$ for every $s' \ne \bar s$.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.UndiscountedQMap

open Cslib.MachineLearning.StochasticApproximation.QLearning

/-- The summary vanishes at the absorbing state. -/
example {S A : Type} [DecidableEq S] (sbar : S) (U : S → Finset A) (hU : ∀ s, (U s).Nonempty)
    (q : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ) :
    minNonterminal sbar U hU q sbar = 0 := by
  simp [minNonterminal]

/-- When the absorbing state is reached at once from every pair, the map is the mean cost. -/
example {S A : Type} [Fintype S] [DecidableEq S] (sbar : S) (U : S → Finset A)
    (hU : ∀ s, (U s).Nonempty) (p : S → A → S → ℝ) (c : S → A → ℝ)
    (hp : ∀ s a s', s' ≠ sbar → p s a s' = 0)
    (q : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ) (j) :
    undiscountedQMap sbar U hU p c q j = c j.1.1.1 j.1.1.2 := by
  simp only [undiscountedQMap]
  rw [Finset.sum_eq_zero fun s' _ ↦ ?_, add_zero]
  by_cases h : s' = sbar
  · subst h
    simp [minNonterminal]
  · rw [hp _ _ _ h, zero_mul]

end CSLibExtTest.MachineLearning.StochasticApproximation.UndiscountedQMap
