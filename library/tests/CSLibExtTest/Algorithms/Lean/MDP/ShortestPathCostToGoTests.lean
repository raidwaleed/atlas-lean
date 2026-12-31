/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ShortestPathCostToGo

/-!
# Tests for costs to go of a stochastic shortest path problem with a termination state

* When the termination state is the only state, every policy is proper. The example assumes a
  transition probability $1$ from the state to itself.
* From the termination state the cost to go of every policy with available actions is $0$. The
  example assumes the hypotheses of the cost-to-go lemma.
* The matrix of a policy built from the transition probabilities of a Markov decision process
  has the entries of its transition matrix. The example assumes nothing.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ShortestPathCostToGo

open Filter Topology Cslib.Algorithms.Lean.MarkovDecision

/-- When the termination state is the only state, every policy is proper. -/
example {A : Type} (p : Unit → A → Unit → ℝ) (hp : ∀ a, p () a () = 1) (π : Unit → A) :
    IsProperPolicy p () π := by
  intro s
  have h : ∀ t, (chainMatrix p π ^ t) s () = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_unique, ih]
      simp [chainMatrix, hp]
  simp only [h]
  exact tendsto_const_nhds

/-- From the termination state the cost to go is $0$. -/
example {S A : Type} [Fintype S] [DecidableEq S] {sbar : S} {U : S → Finset A}
    {p : S → A → S → ℝ} {c : S → A → ℝ} (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hc : ∀ a ∈ U sbar, c sbar a = 0) {π : S → A} (hπ : ∀ s, π s ∈ U s) :
    costToGo p c π sbar = 0 :=
  costToGo_sbar hp0 hp1 habs hc hπ

/-- The matrix of a policy has the entries of the transition matrix. -/
example {S A : Type} (M : MDP S A ℝ) (π : S → A) (s s' : S) :
    chainMatrix M.prob π s s' = transitionMatrix M π s s' := by
  rw [chainMatrix_prob]

end CSLibExtTest.Algorithms.Lean.MDP.ShortestPathCostToGo
