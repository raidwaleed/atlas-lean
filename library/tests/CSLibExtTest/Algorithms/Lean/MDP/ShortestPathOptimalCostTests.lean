/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ShortestPathOptimalCost

/-!
# Tests for optimal costs to go of a stochastic shortest path problem with a termination state

* When some policy is proper and every improper one has an infinite cost to go from some state,
  the optimal cost to go is $0$ at the termination state and the optimal action costs vanish
  there. The example assumes the hypotheses of the optimal-cost lemma.
* When every policy is proper, weights $\xi > 0$ and $\beta < 1$ exist. The example assumes the
  hypotheses of the weights lemma.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ShortestPathOptimalCost

open Cslib.Algorithms.Lean.MarkovDecision

/-- The optimal cost to go is $0$ at the termination state, and so are the optimal action costs
there. -/
example {S A : Type} [Fintype S] [DecidableEq S] {sbar : S} {U : S → Finset A}
    {p : S → A → S → ℝ} {c : S → A → ℝ} (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hc : ∀ a ∈ U sbar, c sbar a = 0) (hU : ∀ s, (U s).Nonempty)
    (hsome : ∃ π : S → A, (∀ s, π s ∈ U s) ∧ IsProperPolicy p sbar π)
    (himp : ∀ π : S → A, (∀ s, π s ∈ U s) → ¬ IsProperPolicy p sbar π →
      ∃ s, costToGo p c π s = ⊤) :
    optimalCostToGo p c U sbar = 0 ∧ ∀ a ∈ U sbar, optimalCostQ p c U sbar a = 0 := by
  obtain ⟨V, -, -, h0, hV⟩ := optimalCostToGo_spec hp0 hp1 habs hc hU hsome himp
  exact ⟨h0, (optimalCostQ_eq hp0 hp1 habs hc hU h0 hV).1⟩

/-- When every policy is proper, weights exist. -/
example {S A : Type} [Fintype S] [DecidableEq S] {sbar : S} {U : S → Finset A}
    {p : S → A → S → ℝ} (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hU : ∀ s, (U s).Nonempty) (hall : ∀ π : S → A, (∀ s, π s ∈ U s) → IsProperPolicy p sbar π) :
    ∃ (ξ : {s // s ≠ sbar} → ℝ) (β : ℝ), (∀ s, 0 < ξ s) ∧ β < 1 ∧
      ∀ (s : {s // s ≠ sbar}) (a : A), a ∈ U s.1 → ∑ y, p s.1 a y.1 * ξ y ≤ β * ξ s :=
  exists_weights_of_forall_isProperPolicy hp0 hp1 habs hU hall

end CSLibExtTest.Algorithms.Lean.MDP.ShortestPathOptimalCost
