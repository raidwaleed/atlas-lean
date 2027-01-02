/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.StochasticApproximation.UndiscountedQLearning

/-!
# Tests for undiscounted Q-learning when every stationary policy is proper

* When every stationary policy is proper, the optimal action costs vanish at the absorbing state
  and are the only fixed point of the undiscounted Q-learning map. The example assumes the
  hypotheses of the fixed-point lemma on the transition probabilities and the costs, and that
  every policy with available actions is proper.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.UndiscountedQLearning

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.MachineLearning.StochasticApproximation.QLearning

/-- When every policy is proper, the optimal action costs vanish at the absorbing state and are
the only fixed point of the map. -/
example {S A : Type} [Fintype S] [DecidableEq S] {sbar : S} {U : S → Finset A}
    (hU : ∀ s, (U s).Nonempty) {p : S → A → S → ℝ} {c : S → A → ℝ}
    (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s') (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1)
    (habs : ∀ a ∈ U sbar, p sbar a sbar = 1) (hc : ∀ a ∈ U sbar, c sbar a = 0)
    (hall : ∀ π : S → A, (∀ s, π s ∈ U s) → IsProperPolicy p sbar π) :
    (∀ a ∈ U sbar, optimalCostQ p c U sbar a = 0) ∧
    ∀ y, undiscountedQMap sbar U hU p c y = y →
      y = fun j ↦ optimalCostQ p c U j.1.1.1 j.1.1.2 := by
  obtain ⟨-, h0, -, huniq⟩ := undiscountedQMap_optimalCostQ hU hp0 hp1 habs hc
    ⟨fun s ↦ (hU s).choose, fun s ↦ (hU s).choose_spec, hall _ fun s ↦ (hU s).choose_spec⟩
    (fun π hπ hnp ↦ absurd (hall π hπ) hnp)
  exact ⟨h0, huniq⟩

end CSLibExtTest.MachineLearning.StochasticApproximation.UndiscountedQLearning
