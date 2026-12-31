/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.GeneralSumStochasticGame
import Mathlib.Tactic

/-!
# Tests for general-sum stochastic games

* With one state and two actions for each player, the payoffs $(1, 0)$ after the joint action
  $(1, 1)$ and $(0, 0)$ after the others, and the state kept, the two payoffs have no constant
  sum. This example assumes nothing.
* A fixed-sum game and its general-sum game have the same $T$-step values and the same guaranteed
  values. This example assumes finitely many states with decidable equality and finitely many
  actions.
* The $1$-step value is the expected payoff of the first step. This example assumes a general-sum
  game with finitely many states with decidable equality and finitely many actions.
-/

namespace CSLibExtTest.GeneralSumStochasticGame

open Cslib.Algorithms.Lean.MarkovDecision

-- A general-sum game on one state with two actions for each player, the payoffs `(1, 0)` after
-- the joint action `(1, 1)` and `(0, 0)` after the others, which keeps the state.
private noncomputable def game : GeneralSumStochasticGame Unit (Fin 2) (Fin 2) where
  reward _ ab := if ab = (1, 1) then 1 else 0
  prob _ _ _ := 1
  adversaryReward _ _ := 0
  stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp⟩

/-- In this game the two payoffs have no constant sum. -/
example : ¬ ∃ c : ℝ, ∀ ab, game.reward () ab + game.adversaryReward () ab = c := by
  rintro ⟨c, hc⟩
  have h1 := hc (1, 1)
  have h0 := hc (0, 0)
  simp [game] at h1 h0
  linarith

/-- A fixed-sum game and its general-sum game have the same $T$-step values and the same
guaranteed values. -/
example {S A B : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (G : FixedSumStochasticGame S A B) (s : S) (π : FixedSumStochasticGame.Policy S A B A)
    (ρ : FixedSumStochasticGame.Policy S A B B) (T : ℕ+) :
    G.toGeneralSum.averageValue s π ρ T = G.averageValue s π ρ T ∧
      G.toGeneralSum.guaranteedValue s π T = G.guaranteedValue s π T :=
  ⟨G.averageValue_toGeneralSum s π ρ T, G.guaranteedValue_toGeneralSum s π T⟩

/-- The $1$-step value is the expected payoff of the first step. -/
example {S A B : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype B]
    (G : GeneralSumStochasticGame S A B) (s : S) (π : FixedSumStochasticGame.Policy S A B A)
    (ρ : FixedSumStochasticGame.Policy S A B B) :
    G.averageValue s π ρ 1 =
      HistoryPolicy.expectedReward G.toMDP G.stochastic (G.jointPolicy π ρ) s 0 := by
  rw [G.averageValue_eq_sum_expectedReward]
  simp

end CSLibExtTest.GeneralSumStochasticGame
