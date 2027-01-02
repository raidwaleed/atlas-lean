/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.KnownStateActionMDPOptimism
import Mathlib.Tactic

/-!
# Tests for the optimism of known state-action MDPs

* The two items of the lemma for every finite stochastic MDP with rewards in $[0, 1]$, every
  table $U$ with $0 \le U \le 1/(1 - \gamma)$ and every finite set of pairs. This example assumes
  these hypotheses.
* An MDP with one state, two actions, rewards $0$ and the pair of the second action unknown, with
  $\gamma = 1/2$ and $U = 2$: the unknown pair has the optimal action value $2$ in the known
  state-action MDP, and the optimal value of the known state-action MDP at the state of the MDP is
  at least $2$. This example assumes nothing.
* For the same MDP, the optimal value of the MDP is $0$, and with $U = 2$ it is at most that of the
  known state-action MDP. This example assumes nothing.
* For the same MDP with the table $U = 3$, which is above $1/(1 - \gamma) = 2$, the unknown pair
  has the optimal action value $3$: the bound of item 1 needs $U \le 1/(1 - \gamma)$. This example
  assumes nothing.
-/

namespace CSLibExtTest.KnownStateActionMDPOptimism

open Cslib.Algorithms.Lean.MarkovDecision

/-- For a finite stochastic MDP with rewards in $[0, 1]$, $0 \le \gamma < 1$, a table $U$ with
$0 \le U \le 1/(1 - \gamma)$ and a finite set $K$ of pairs, the optimal action values of the known
state-action MDP lie in $[0, 1/(1 - \gamma)]$ and equal $U$ outside $K$, and they and the optimal
values dominate those of the MDP when $U$ dominates its optimal action values. -/
example {S A : Type} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) {U : S → A → ℝ}
    (hU : ∀ s a, U s a ∈ Set.Icc 0 (1 / (1 - γ))) (K : Finset (S × A)) (s : S) (a : A) :
    (qValue (knownStateActionMDP M γ U K) γ
        (optimalValue (knownStateActionMDP M γ U K) γ hM.knownStateActionMDP hγ0 hγ1) (.inl s) a ∈
          Set.Icc 0 (1 / (1 - γ)) ∧
      ((s, a) ∉ K → qValue (knownStateActionMDP M γ U K) γ
        (optimalValue (knownStateActionMDP M γ U K) γ hM.knownStateActionMDP hγ0 hγ1) (.inl s) a =
          U s a)) ∧
    ((∀ s' a', qValue M γ (optimalValue M γ hM hγ0 hγ1) s' a' ≤ U s' a') →
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤
          qValue (knownStateActionMDP M γ U K) γ
            (optimalValue (knownStateActionMDP M γ U K) γ hM.knownStateActionMDP hγ0 hγ1)
            (.inl s) a ∧
        optimalValue M γ hM hγ0 hγ1 s ≤
          optimalValue (knownStateActionMDP M γ U K) γ hM.knownStateActionMDP hγ0 hγ1 (.inl s)) :=
  known_state_action_mdp_optimistic hM hγ0 hγ1 hr hU s a

/-- The MDP with one state, the actions *false* and *true*, rewards $0$ and the only transition
probability $1$. -/
private def flat : MDP Unit Bool ℝ := ⟨fun _ _ => 0, fun _ _ _ => 1⟩

-- The one-state MDP is stochastic.
private theorem flat_stochastic : flat.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [flat]⟩

/-- For the one-state MDP with $\gamma = 1/2$, $U = 2$ and only the pair of the action *false*
known, the pair of *true* has the optimal action value $2$ in the known state-action MDP, and the
optimal value there is at least $2$ at the state of the MDP. -/
example :
    qValue (knownStateActionMDP flat (1 / 2) (fun _ _ => 2) {((), false)}) (1 / 2)
        (optimalValue (knownStateActionMDP flat (1 / 2) (fun _ _ => 2) {((), false)}) (1 / 2)
          flat_stochastic.knownStateActionMDP (by norm_num) (by norm_num)) (.inl ()) true = 2 ∧
      2 ≤ optimalValue (knownStateActionMDP flat (1 / 2) (fun _ _ => 2) {((), false)}) (1 / 2)
          flat_stochastic.knownStateActionMDP (by norm_num) (by norm_num) (.inl ()) := by
  have hq := qValue_optimalValue_knownStateActionMDP_of_not_mem (U := fun _ _ => (2 : ℝ))
    (K := {((), false)}) flat_stochastic (γ := 1 / 2) (by norm_num) (by norm_num)
    (s := ()) (a := true) (by simp)
  refine ⟨hq, ?_⟩
  rw [← congrFun (bellman_optimalValue flat_stochastic.knownStateActionMDP _ _) (.inl ())]
  exact hq.symm.le.trans (Finset.le_sup' _ (Finset.mem_univ true))

/-- For the one-state MDP with $\gamma = 1/2$, $U = 2$ and only the pair of *false* known, the
optimal value of the MDP is $0$ and is at most that of the known state-action MDP. -/
example :
    optimalValue flat (1 / 2) flat_stochastic (by norm_num) (by norm_num) () = 0 ∧
      optimalValue flat (1 / 2) flat_stochastic (by norm_num) (by norm_num) () ≤
        optimalValue (knownStateActionMDP flat (1 / 2) (fun _ _ => 2) {((), false)}) (1 / 2)
          flat_stochastic.knownStateActionMDP (by norm_num) (by norm_num) (.inl ()) := by
  have h0 : optimalValue flat (1 / 2) flat_stochastic (by norm_num) (by norm_num) = 0 := by
    refine (eq_optimalValue_of_bellman_eq flat_stochastic _ _ ?_).symm
    funext s
    simp [bellman, qValue, flat]
  refine ⟨by rw [h0]; rfl, optimalValue_le_optimalValue_knownStateActionMDP flat_stochastic _ _
    (fun s a => ?_) ()⟩
  rw [h0]
  simp [qValue, flat]

/-- For the one-state MDP with $\gamma = 1/2$ and the table $U = 3$, above $1/(1 - \gamma) = 2$,
the unknown pair of *true* has the optimal action value $3$ in the known state-action MDP. -/
example :
    qValue (knownStateActionMDP flat (1 / 2) (fun _ _ => 3) {((), false)}) (1 / 2)
        (optimalValue (knownStateActionMDP flat (1 / 2) (fun _ _ => 3) {((), false)}) (1 / 2)
          flat_stochastic.knownStateActionMDP (by norm_num) (by norm_num)) (.inl ()) true = 3 :=
  qValue_optimalValue_knownStateActionMDP_of_not_mem flat_stochastic _ _ (by simp)

end CSLibExtTest.KnownStateActionMDPOptimism
