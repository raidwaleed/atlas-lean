/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.BeliefMDPFiniteHorizon

/-!
# Tests for the belief MDP of a finite POMDP

* With one state, one action, reward $1$ and one observation, the best expected reward over $H$
  steps from the point mass is $H$.
* Every policy earns at most the value of the belief MDP.

Each example states its assumptions in its docstring.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.BeliefMDPFiniteHorizon

open Cslib.Algorithms.Lean.MarkovDecision Finset

-- The POMDP with one state, one action, one observation and reward `1`.
private def loop : POMDP Unit Unit Unit ℝ where
  reward _ _ := 1
  prob _ _ _ := 1
  obs _ _ _ := 1

-- The POMDP `loop` is stochastic.
private theorem loop_stochastic : loop.Stochastic :=
  ⟨⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [loop]⟩, fun _ _ _ => zero_le_one,
    fun _ _ => by simp [loop]⟩

-- The `k`-step unnormalized value of `loop` at the point mass is `k`.
private theorem value_loop (k : ℕ) : NoisierObservations.value loop 1 k (fun _ => 1) = k := by
  induction k with
  | zero => simp [NoisierObservations.value]
  | succ k ih =>
    rw [POMDP.value_succ_eq_sup']
    have hnext : ∀ a o, NoisierObservations.beliefStep loop (fun _ => 1) a o = fun _ => 1 :=
      fun a o => by
        funext y
        simp [NoisierObservations.beliefStep, loop]
    simp only [POMDP.beliefQ, hnext, ih, Fintype.univ_unit, sum_singleton, sup'_singleton]
    simp [loop]
    ring

/-- With one state, one action, one observation, reward $1$ and horizon $H$, the supremum of the
$H$-step value over all policies from the point mass is $H$. -/
example (H : ℕ) : ⨆ π : ObsPolicy Unit Unit, loop.finiteHorizonValue (fun _ => 1) π H = H := by
  rw [POMDP.iSup_finiteHorizonValue loop_stochastic (fun _ => zero_le_one),
    POMDP.beliefValue_eq_value loop_stochastic H _ (fun _ => zero_le_one), value_loop]

/-- For a stochastic POMDP with finitely many states and observations, a nonempty finite set of
actions and a nonnegative initial vector $b_0$ on the states, a belief included, every policy earns
over $H$ steps at most the value $V_H(b_0)$ of the belief MDP. -/
example {S A O : Type} [Fintype S] [Fintype A] [Fintype O] [Nonempty A] (M : POMDP S A O ℝ)
    (hM : M.Stochastic) {b₀ : S → ℝ} (hb₀ : ∀ s, 0 ≤ b₀ s) (π : ObsPolicy A O) (H : ℕ) :
    M.finiteHorizonValue b₀ π H ≤ M.beliefValue H b₀ :=
  POMDP.finiteHorizonValue_le_beliefValue hM hb₀ π H

end CSLibExtTest.Algorithms.Lean.MDP.BeliefMDPFiniteHorizon
