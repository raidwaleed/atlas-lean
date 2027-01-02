/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.KnownStateActionMDPValueBound
import Mathlib.Tactic

/-!
# Tests for the value bound of known state-action MDPs

* The bound $V_{\max} + c$ with $c = \max_{(s', a')} Q(s', a')$, for a finite stochastic MDP with
  rewards in $[0, 1]$, a nonempty set of states, $V^*_M \le V_{\max}$ and $c \ge 0$. This example
  assumes these hypotheses.
* An MDP with one state, two actions and rewards $0$, so $V^*_M = 0$, with $\gamma = 1/2$, the table
  $Q = 2$ and no pair known: the optimal value of the known state-action MDP at the state of the
  MDP is $2 = V_{\max} + c$ for $V_{\max} = 0$ and $c = 2$, so the bound is reached there. This
  example assumes nothing.
* The same MDP with the negative table $Q = -1$ and the second action unknown: the bound
  $2 V_{\max}$ with $V_{\max} = 0$ gives an optimal value at most $0$ at the state of the MDP. This
  example assumes nothing.
-/

namespace CSLibExtTest.KnownStateActionMDPValueBound

open Cslib.Algorithms.Lean.MarkovDecision

/-- For a finite stochastic MDP with rewards in $[0, 1]$, a nonempty set of states,
$0 \le \gamma < 1$, $V^*_M \le V_{\max}$, a table $Q$ with $c = \max_{(s', a')} Q(s', a') \ge 0$
and a finite set $K$ of pairs, the optimal value of the known state-action MDP at every state of
the MDP is at most $V_{\max} + c$. -/
example {S A : Type} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A] [DecidableEq S]
    [DecidableEq A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) {Vmax : ℝ}
    (hV : ∀ s, optimalValue M γ hM hγ0 hγ1 s ≤ Vmax) {Q : S → A → ℝ}
    (hc : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun p : S × A => Q p.1 p.2))
    (K : Finset (S × A)) (s : S) :
    optimalValue (knownStateActionMDP M γ Q K) γ hM.knownStateActionMDP hγ0 hγ1 (.inl s) ≤
      Vmax + Finset.univ.sup' Finset.univ_nonempty (fun p : S × A => Q p.1 p.2) :=
  optimalValue_knownStateActionMDP_le_add hM hγ0 hγ1 hr hV hc
    (fun s a => Finset.le_sup' (fun p : S × A => Q p.1 p.2) (Finset.mem_univ (s, a))) s

/-- The MDP with one state, the actions *false* and *true*, rewards $0$ and the only transition
probability $1$. -/
private def flat : MDP Unit Bool ℝ := ⟨fun _ _ => 0, fun _ _ _ => 1⟩

-- The one-state MDP is stochastic.
private theorem flat_stochastic : flat.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [flat]⟩

-- The one-state MDP has the optimal value `0`.
private theorem optimalValue_flat :
    optimalValue flat (1 / 2) flat_stochastic (by norm_num) (by norm_num) = 0 := by
  refine (eq_optimalValue_of_bellman_eq flat_stochastic _ _ ?_).symm
  funext s
  simp [bellman, qValue, flat]

/-- For the one-state MDP with $\gamma = 1/2$, the table $Q = 2$ and no pair known, the optimal
value of the known state-action MDP at the state of the MDP is $2$, which is the bound
$V_{\max} + c$ for $V_{\max} = 0$ and $c = 2$. -/
example :
    optimalValue (knownStateActionMDP flat (1 / 2) (fun _ _ => 2) ∅) (1 / 2)
        flat_stochastic.knownStateActionMDP (by norm_num) (by norm_num) (.inl ()) = 2 ∧
      optimalValue (knownStateActionMDP flat (1 / 2) (fun _ _ => 2) ∅) (1 / 2)
        flat_stochastic.knownStateActionMDP (by norm_num) (by norm_num) (.inl ()) ≤ 0 + 2 := by
  have hb := optimalValue_knownStateActionMDP_le_add (K := ∅) flat_stochastic
    (γ := 1 / 2) (by norm_num) (by norm_num) (fun _ _ => by simp [flat]) (Vmax := 0)
    (fun s => (congrFun optimalValue_flat s).le) (Q := fun _ _ => (2 : ℝ)) (by norm_num)
    (fun _ _ => le_rfl) ()
  refine ⟨?_, hb⟩
  have hz : ∀ p : {p : Unit × Bool // p ∉ (∅ : Finset (Unit × Bool))},
      optimalValue (knownStateActionMDP flat (1 / 2) (fun _ _ => 2) ∅) (1 / 2)
        flat_stochastic.knownStateActionMDP (by norm_num) (by norm_num) (.inr p) = 2 :=
    fun p => optimalValue_knownStateActionMDP_inr flat_stochastic _ _ p
  rw [← congrFun (bellman_optimalValue flat_stochastic.knownStateActionMDP _ _) (.inl ())]
  simp only [bellman, qValue_knownStateActionMDP_inl_of_not_mem _ _ _ _
    (Finset.notMem_empty _), hz]
  norm_num

/-- For the one-state MDP with $\gamma = 1/2$, the negative table $Q = -1$ and only the pair of
*false* known, the optimal value of the known state-action MDP at the state of the MDP is at most
$2 V_{\max} = 0$. -/
example :
    optimalValue (knownStateActionMDP flat (1 / 2) (fun _ _ => -1) {((), false)}) (1 / 2)
      flat_stochastic.knownStateActionMDP (by norm_num) (by norm_num) (.inl ()) ≤ 2 * (0 : ℝ) :=
  optimalValue_knownStateActionMDP_le_two_mul (Vmax := 0) flat_stochastic _ _
    (fun _ _ => by simp [flat]) (fun s => (congrFun optimalValue_flat s).le)
    (fun _ _ => by norm_num) ()

end CSLibExtTest.KnownStateActionMDPValueBound
