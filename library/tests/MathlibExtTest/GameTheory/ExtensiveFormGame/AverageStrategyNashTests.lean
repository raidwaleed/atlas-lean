/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ExtensiveFormGame.AverageStrategyNash

/-!
# Tests for the approximate Nash equilibrium of the average strategies

The examples hold in a finite extensive-form game $t$ with finite nonempty action sets, for
behavior profiles $\sigma^1, \dots, \sigma^T$ with $T \ge 1$, with $\bar\sigma_j^T$ the
realization-weighted average strategy of a player $j$ for a fallback behavior strategy $\nu$ of
$j$, and $u_k$ the expected terminal payoff of a player $k$:

* if every round plays the same profile $\sigma$, then for a player $j$ with perfect recall,
  every behavior profile $\rho$ and every player $k$,
  $u_k(\bar\sigma_j^T, \rho_{-j}) = u_k(\sigma_j, \rho_{-j})$;
* in a two-player game in which both players have perfect recall and the payoffs of the two
  players add up to $0$ at every terminal history, if the average overall regret $R_i^T$ of each
  player is at most $0$, then the profile of the average strategies is a behavioral Nash
  equilibrium.
-/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.AverageStrategyNash

open MathlibExt.GameTheory ExtensiveFormGame Finset

/-- In a finite extensive-form game $t$ with finite nonempty action sets, if each of $T \ge 1$
rounds plays the same behavior profile $\sigma$ and a player $j$ has perfect recall, then for
every fallback strategy $\nu$ of $j$, every behavior profile $\rho$ and every player $k$, the
expected payoff of $k$ when $j$ plays its realization-weighted average strategy and the others
play $\rho$ is the expected payoff of $k$ when $j$ plays $\sigma_j$ and the others play
$\rho$. -/
example {ι : Type} {I : ι → Type} {A : ∀ i, I i → Type} [DecidableEq ι] [∀ i h, Fintype (A i h)]
    [∀ i h, Nonempty (A i h)] (t : ExtensiveFormGame ι I A) (j : ι) (hr : t.PerfectRecall j)
    {T : ℕ} (hT : 0 < T) (σ : ∀ i, BehaviorStrategy A i) (ν : BehaviorStrategy A j)
    (ρ : ∀ i, BehaviorStrategy A i) (k : ι) :
    t.expectedPayoff (t.behaviorDistribution
        (Function.update ρ j (t.averageBehaviorStrategy j (fun _ : Fin T ↦ σ) ν))) k =
      t.expectedPayoff (t.behaviorDistribution (Function.update ρ j (σ j))) k := by
  rw [expectedPayoff_update_averageBehaviorStrategy hr hT, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

/-- In a finite two-player extensive-form game $t$ with finite nonempty action sets in which both
players have perfect recall and the payoffs of the two players add up to $0$ at every terminal
history, if the average overall regret of each player over behavior profiles
$\sigma^1, \dots, \sigma^T$ with $T \ge 1$ is at most $0$, then the profile of their
realization-weighted average strategies, with any fallback strategies, is a behavioral Nash
equilibrium. -/
example {I : Fin 2 → Type} {A : ∀ i, I i → Type} [∀ i h, Fintype (A i h)]
    [∀ i h, Nonempty (A i h)] (t : ExtensiveFormGame (Fin 2) I A) (hr : ∀ i, t.PerfectRecall i)
    (hzero : ∀ l, t.leafPayoff l 0 + t.leafPayoff l 1 = 0) {T : ℕ} (hT : 1 ≤ T)
    (σs : Fin T → ∀ i, BehaviorStrategy A i) (ν : ∀ i, BehaviorStrategy A i)
    (hR : ∀ i, t.overallRegret i σs ≤ 0) :
    t.IsBehavioralNash fun j ↦ t.averageBehaviorStrategy j σs (ν j) := fun i τ ↦ by
  have h := expectedPayoff_update_averageBehaviorStrategy_le hr hzero hT σs ν hR i τ
  simpa using h

end MathlibExtTest.GameTheory.ExtensiveFormGame.AverageStrategyNash
