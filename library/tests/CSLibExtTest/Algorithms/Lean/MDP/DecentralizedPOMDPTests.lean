/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.DecentralizedPOMDP

/-!
# Tests for decentralized POMDPs

* With a constant reward $c$, every joint policy has value $h c$ over $h$ stages.
* At stage $0$ every agent plays the action of its local policy at the empty sequence.
* The decentralized POMDP of one agent of a stochastic POMDP is stochastic.

Each example states its assumptions in its docstring.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.DecentralizedPOMDP

open Cslib.Algorithms.Lean.MarkovDecision Finset

/-- For a stochastic decentralized POMDP with finitely many states, actions and observations whose
reward is a constant $c$, every joint policy for a horizon $h \ge 1$ has value $h c$. -/
example {n : ℕ} {S : Type} {A O : Fin n → Type} [Fintype S] [∀ i, Fintype (A i)]
    [∀ i, Fintype (O i)] (M : DecPOMDP n S A O) (hM : M.Stochastic) (c : ℝ)
    (hc : ∀ s a, M.reward s a = c) {h : ℕ} [NeZero h] (π : DecPOMDP.JointPolicy h A O) :
    M.value π = h * c := by
  have hw := POMDP.sum_weight M.toPOMDP π.toObsPolicy hM.1 hM.2.2 h
  simp only [DecPOMDP.value, POMDP.finiteHorizonValue]
  change ∑ τ, M.toPOMDP.weight M.init π.toObsPolicy h τ * ∑ j : Fin h, M.reward _ _ = _
  simp only [hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, hw, one_mul]

/-- For a decentralized POMDP and a joint policy for a horizon $h \ge 1$, at the empty history
every agent $i$ plays the action $\pi_i$ assigns to the empty observation sequence. -/
example {n : ℕ} {A O : Fin n → Type} {h : ℕ} [NeZero h] (π : DecPOMDP.JointPolicy h A O)
    (i : Fin n) :
    π.jointAction 0 PUnit.unit i = π i ⟨0, NeZero.pos h⟩ Fin.elim0 := by
  rw [DecPOMDP.JointPolicy.jointAction_of_lt π (NeZero.pos h)]
  rfl

/-- For a stochastic POMDP with finitely many states and observations and a belief $b_0$, a
nonnegative vector on the states with $\sum_s b_0(s) = 1$, the decentralized POMDP of one agent is
stochastic. -/
example {S A O : Type} [Fintype S] [Fintype O] (M : POMDP S A O ℝ) (hM : M.Stochastic)
    {b₀ : S → ℝ} (hb₀ : ∀ s, 0 ≤ b₀ s) (hb₁ : ∑ s, b₀ s = 1) : (DecPOMDP.ofPOMDP M b₀).Stochastic :=
  DecPOMDP.ofPOMDP_stochastic hM hb₀ hb₁

end CSLibExtTest.Algorithms.Lean.MDP.DecentralizedPOMDP
