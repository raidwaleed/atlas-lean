/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PartialMonitoring.MinimaxRegret

/-!
# Tests for the minimax regret of a finite partial-monitoring game

The examples hold for every game with $k \ge 1$ actions, $d \ge 1$ outcomes and a signal alphabet:

* the signal of an action in a round is its feedback entry at the outcome of that round;
* with losses in $[0, 1]$, the regret of every policy against every sequence of $n$ outcomes is at
  least $-n$;
* the minimax regret is nonnegative;
* a game whose first action has loss $0$ and the other actions loss $1$ at every outcome has
  minimax regret $0$, whatever the signals.
-/

namespace Cslib.MachineLearning.PartialMonitoring.MinimaxRegretTest

open Cslib.MachineLearning.PartialMonitoring Cslib.MachineLearning.Bandit.Adversarial

variable {k d n : ℕ} {Sig : Type}

/-- In a game with feedback table $\Phi$, against a sequence $i_{1:n}$ of outcomes, the signal of
action $a$ in round $t$ is $\Phi_{a i_t}$. -/
example (G : Game k d Sig) (i : Fin n → Fin d) (t : Fin n) (a : Fin k) :
    G.signals i t a = G.feedback a (i t) :=
  rfl

/-- In a game with $k \ge 1$ actions and losses in $[0, 1]$, the expected regret of every policy
against every sequence of $n$ outcomes is at least $-n$. -/
example [NeZero k] (G : Game k d Sig) (hL : ∀ a i, G.loss a i ∈ Set.Icc (0 : ℝ) 1)
    (π : Policy k Sig) (i : Fin n → Fin d) : -(n : ℝ) ≤ G.regret π i := by
  have h := G.neg_le_regret (m := 0) (M := 1) (fun a i ↦ (hL a i).1) (fun a i ↦ (hL a i).2) π i
  simpa using h

/-- The minimax regret of a game with $k \ge 1$ actions and $d \ge 1$ outcomes is nonnegative at
every horizon. -/
example [NeZero k] [NeZero d] (G : Game k d Sig) (n : ℕ) : 0 ≤ G.minimaxRegret n :=
  G.minimaxRegret_nonneg n

/-- A game with $k \ge 1$ actions, $d \ge 1$ outcomes and any feedback table, in which the first
action has loss $0$ and every other action loss $1$ at every outcome, has minimax regret $0$ at
every horizon. -/
example [NeZero k] [NeZero d] (Φ : Fin k → Fin d → Sig) (n : ℕ) :
    (⟨fun a _ ↦ if a = ⟨0, Nat.pos_of_neZero k⟩ then 0 else 1, Φ⟩ : Game k d Sig).minimaxRegret n
      = 0 := by
  refine Game.minimaxRegret_eq_zero _ n ⟨0, Nat.pos_of_neZero k⟩ fun b i ↦ ?_
  simp only [ite_true]
  split_ifs <;> norm_num

end Cslib.MachineLearning.PartialMonitoring.MinimaxRegretTest
