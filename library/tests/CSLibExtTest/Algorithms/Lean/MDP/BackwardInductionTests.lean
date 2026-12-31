/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.BackwardInduction

/-!
# Tests for finite-horizon backward induction

* With one state, one action and reward $1$, the best expected total reward over $H$ stages
  is $H$.
* Every history-dependent randomized policy earns at most the backward value.

Each example states its assumptions in its docstring.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.BackwardInduction

open Cslib.Algorithms.Lean.MarkovDecision Finset

-- The Markov decision process with one state, one action, reward `1` and the only transition.
private def loop : MDP Unit Unit ℝ where
  reward _ _ := 1
  prob _ _ _ := 1

-- The process `loop` is stochastic.
private theorem loop_stochastic : loop.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [loop]⟩

-- The `k`-step value of `loop` is `k`.
private theorem finiteHorizonValue_loop (k : ℕ) :
    FiniteHorizon.finiteHorizonValue loop 1 k () = k := by
  induction k with
  | zero => simp [FiniteHorizon.finiteHorizonValue_zero]
  | succ k ih =>
    rw [FiniteHorizon.finiteHorizonValue_succ]
    change 1 + 1 * ∑ _ : Unit, 1 * FiniteHorizon.finiteHorizonValue loop 1 k () = _
    simp only [ih, Fintype.univ_unit, sum_singleton, one_mul, Nat.cast_succ]
    ring

/-- With one state, one action, reward $1$ and horizon $H$, the supremum of the expected total
reward over all history-dependent randomized policies is $H$. -/
example (H : ℕ) :
    ⨆ π : HistoryPolicy (fun _ : Unit => (Set.univ : Set Unit)),
      HistoryPolicy.totalReward loop loop_stochastic π () H = H := by
  rw [HistoryPolicy.iSup_totalReward, sup_backwardQ loop (Nat.zero_le H), Nat.sub_zero,
    finiteHorizonValue_loop]

/-- For a stochastic Markov decision process with finitely many states, a nonempty finite set of
actions and any available actions, every history-dependent randomized policy earns over $H$ stages
at most the backward value $\max_a Q_0(s, a)$ from every state $s$. -/
example {S A : Type} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] (M : MDP S A ℝ)
    (hM : M.Stochastic) {available : S → Set A} (π : HistoryPolicy available) (s : S) (H : ℕ) :
    HistoryPolicy.totalReward M hM π s H ≤ univ.sup' univ_nonempty (backwardQ M H 0 s) :=
  HistoryPolicy.totalReward_le M hM π s H

end CSLibExtTest.Algorithms.Lean.MDP.BackwardInduction
