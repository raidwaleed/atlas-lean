/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.StochasticApproximation.UndiscountedQLearningBounded

/-!
# Tests for undiscounted Q-learning when its iterates stay bounded

* When every stationary policy is proper, the hypotheses on policies of the theorem hold: some
  policy is proper, and no policy is improper. The example assumes nonempty sets $U(s)$ and that
  every policy with available actions is proper.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.UndiscountedQLearningBounded

open Cslib.Algorithms.Lean.MarkovDecision

/-- When every policy is proper, some policy is proper and every improper one has an infinite
cost to go from some state. -/
example {S A : Type} [Fintype S] [DecidableEq S] {sbar : S} {U : S → Finset A}
    (hU : ∀ s, (U s).Nonempty) {p : S → A → S → ℝ} {c : S → A → ℝ}
    (hall : ∀ π : S → A, (∀ s, π s ∈ U s) → IsProperPolicy p sbar π) :
    (∃ π : S → A, (∀ s, π s ∈ U s) ∧ IsProperPolicy p sbar π) ∧
    ∀ π : S → A, (∀ s, π s ∈ U s) → ¬ IsProperPolicy p sbar π → ∃ s, costToGo p c π s = ⊤ :=
  ⟨⟨fun s ↦ (hU s).choose, fun s ↦ (hU s).choose_spec, hall _ fun s ↦ (hU s).choose_spec⟩,
    fun π hπ hnp ↦ absurd (hall π hπ) hnp⟩

end CSLibExtTest.MachineLearning.StochasticApproximation.UndiscountedQLearningBounded
