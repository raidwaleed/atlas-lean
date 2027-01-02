/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.KnownStateActionMDP
import Mathlib.Tactic

/-!
# Tests for known state-action MDPs

The examples use a Markov decision process with the two states *false* and *true* and the two
actions *false* and *true*: the action *false* stays and pays $0$, the action *true* moves to the
other state and pays $1$. The discount is $\gamma = 1/2$, the table is $Q = 1$ and the known pairs
are the action *false* at both states, unless an example says otherwise.

* The known state-action MDP is stochastic and its rewards lie in $[0, 1]$. This example assumes
  nothing.
* At the new state of the unknown pair of the action *true* at the state *false*, every
  deterministic stationary policy and the optimal value have the value $1$. This example assumes
  a deterministic stationary policy.
* The action value of that unknown pair against any real function $V$ is $1/2 + V(z)/2$, where $z$
  is its new state. This example assumes a function $V$.
* With every pair known, the action values of the known state-action MDP at the states of the
  base MDP are those of the base MDP. This example assumes a function $V$.
* With no pair known, every new state has the value $Q = 1$ under every deterministic stationary
  policy. This example assumes a deterministic stationary policy and a new state.
-/

namespace CSLibExtTest.KnownStateActionMDP

open Cslib.Algorithms.Lean.MarkovDecision

/-- The two-state MDP: the action *false* stays and pays $0$, the action *true* moves to the
other state and pays $1$. -/
private def flip : MDP Bool Bool ℝ :=
  ⟨fun _ a => if a then 1 else 0, fun s a s' => if (if a then !s else s) = s' then 1 else 0⟩

-- The two-state MDP is stochastic.
private theorem flip_stochastic : flip.Stochastic :=
  ⟨fun s a s' => by cases s <;> cases a <;> cases s' <;> simp [flip],
    fun s a => by cases s <;> cases a <;> simp [flip]⟩

/-- With $\gamma = 1/2$, $Q = 1$ and the action *false* known at both states, the known
state-action MDP of the two-state MDP is stochastic and its rewards lie in $[0, 1]$. -/
example :
    (knownStateActionMDP flip (1 / 2) (fun _ _ => 1) {(false, false), (true, false)}).Stochastic ∧
      ∀ x a, (knownStateActionMDP flip (1 / 2) (fun _ _ => 1)
      {(false, false), (true, false)}).reward x a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨flip_stochastic.knownStateActionMDP, knownStateActionMDP_reward_mem_Icc (by norm_num)
    (fun s a => by cases a <;> simp [flip]) (fun _ _ => by norm_num)⟩

/-- With $\gamma = 1/2$, $Q = 1$ and the action *false* known at both states, every deterministic
stationary policy, and the optimal value, have the value $1$ at the new state of the pair of the
action *true* at the state *false*. -/
example (π : KnownState Bool Bool {(false, false), (true, false)} → Bool) :
    policyValue (knownStateActionMDP flip (1 / 2) (fun _ _ => 1) {(false, false), (true, false)})
        (1 / 2) flip_stochastic.knownStateActionMDP (by norm_num) (by norm_num) π
        (.inr ⟨(false, true), by decide⟩) = 1 ∧
      optimalValue (knownStateActionMDP flip (1 / 2) (fun _ _ => 1)
        {(false, false), (true, false)}) (1 / 2) flip_stochastic.knownStateActionMDP
        (by norm_num) (by norm_num) (.inr ⟨(false, true), by decide⟩) = 1 :=
  ⟨policyValue_knownStateActionMDP_inr flip_stochastic _ _ π _,
    optimalValue_knownStateActionMDP_inr flip_stochastic _ _ _⟩

/-- With $\gamma = 1/2$, $Q = 1$ and the action *false* known at both states, the action value of
the unknown pair of the action *true* at the state *false* against any real function $V$ is
$1/2 + V(z)/2$, with $z$ the new state of that pair. -/
example (V : KnownState Bool Bool {(false, false), (true, false)} → ℝ) :
    qValue (knownStateActionMDP flip (1 / 2) (fun _ _ => 1) {(false, false), (true, false)})
      (1 / 2) V (.inl false) true = 1 / 2 + V (.inr ⟨(false, true), by decide⟩) / 2 := by
  rw [qValue_knownStateActionMDP_inl_of_not_mem _ _ _ _ (by decide)]
  ring

/-- With every pair known, the action values of the known state-action MDP of the two-state MDP at
its states are those of the two-state MDP against the restriction of any real function $V$. -/
example (V : KnownState Bool Bool Finset.univ → ℝ) (s a : Bool) :
    qValue (knownStateActionMDP flip (1 / 2) (fun _ _ => 1) Finset.univ) (1 / 2) V (.inl s) a =
      qValue flip (1 / 2) (V ∘ Sum.inl) s a :=
  qValue_knownStateActionMDP_inl_of_mem _ _ _ _ (Finset.mem_univ _) V

/-- With no pair known, every new state of the known state-action MDP of the two-state MDP, with
$\gamma = 1/2$ and $Q = 1$, has the value $1$ under every deterministic stationary policy. -/
example (π : KnownState Bool Bool ∅ → Bool) (p : {p : Bool × Bool // p ∉ (∅ : Finset _)}) :
    policyValue (knownStateActionMDP flip (1 / 2) (fun _ _ => 1) ∅) (1 / 2)
      flip_stochastic.knownStateActionMDP (by norm_num) (by norm_num) π (.inr p) = 1 :=
  policyValue_knownStateActionMDP_inr flip_stochastic _ _ π p

end CSLibExtTest.KnownStateActionMDP
