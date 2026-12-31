/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.InPlaceValueIteration
import Mathlib.Tactic

/-!
# Tests for in-place value iteration

Every example takes a Markov decision process $M$ with finitely many states and a finite nonempty
set of actions, both with decidable equality, and real rewards and transition probabilities.

* The sweep along the empty list leaves every table unchanged. This example assumes nothing more.
* The sweep along a list with one pair changes no other entry. This example assumes nothing more.
* Sweeps over all pairs that alternate between the orders of two lists, each holding every pair,
  contract by $\gamma$ at each sweep. This example assumes stochastic transitions and
  $0 \le \gamma < 1$.
* With one state, two actions of rewards $1$ and $2$, $\gamma = 1/2$ and the zero table, two sweeps
  in opposite orders end with the entries $2$ and $3$, and two sweeps in the same order end with
  $5/2$ and $3$: the tables depend on the orders.
* A policy greedy for the optimal action values is optimal. This example assumes stochastic
  transitions and $0 \le \gamma < 1$.
-/

namespace CSLibExtTest.InPlaceValueIteration

open Finset Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]

/-- The sweep along the empty list leaves every table unchanged. -/
example (M : MDP S A ℝ) (γ : ℝ) (Q : S → A → ℝ) : M.inPlaceSweep γ [] Q = Q := rfl

/-- The sweep along a list with one pair changes no other entry. -/
example (M : MDP S A ℝ) (γ : ℝ) (Q : S → A → ℝ) (p : S × A) (s : S) (a : A) (h : (s, a) ≠ p) :
    M.inPlaceSweep γ [p] Q s a = Q s a := by
  simp [MDP.inPlaceSweep, MDP.inPlaceUpdate, h]

/-- Sweeps over all pairs that alternate between the orders of two lists, each holding every pair,
contract by $\gamma$ at each sweep. -/
example (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ℓ ℓ' : List (S × A)) (hℓ : ∀ p, p ∈ ℓ) (hℓ' : ∀ p, p ∈ ℓ') (Q : S → A → ℝ) (e : ℝ)
    (hQ : ∀ s a, |Q s a - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤ e) (N : ℕ) (s : S)
    (a : A) :
    |M.inPlaceSweeps γ (fun n => if Even n then ℓ else ℓ') Q N s a -
        qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤ γ ^ N * e :=
  MDP.abs_inPlaceSweeps_sub_le hM hγ0 hγ1 (K := univ)
    (fun n p => by by_cases h : Even n <;> simp [h, hℓ p, hℓ' p])
    (fun s a h => absurd (mem_univ _) h) hQ N s a

/-- One state and two actions, false of reward $1$ and true of reward $2$. -/
def twoActions : MDP Unit Bool ℝ where
  prob _ _ _ := 1
  reward _ a := if a then 2 else 1

/-- Two sweeps in opposite orders, first the action of reward $2$ first, end with the entries $2$
and $3$. -/
example :
    twoActions.inPlaceSweeps (1 / 2)
        (fun n => if n = 0 then [((), true), ((), false)] else [((), false), ((), true)]) 0 2 () =
      fun a => if a then 3 else 2 := by
  funext a
  cases a <;>
    norm_num [MDP.inPlaceSweeps, MDP.inPlaceSweep, MDP.inPlaceUpdate, qValue, twoActions,
      Fintype.univ_bool]

/-- Two sweeps in the same order, the action of reward $2$ first, end with the entries $5/2$ and
$3$. -/
example :
    (twoActions.inPlaceSweep (1 / 2) [((), true), ((), false)])^[2] 0 () =
      fun a => if a then 3 else 5 / 2 := by
  funext a
  cases a <;>
    norm_num [MDP.inPlaceSweep, MDP.inPlaceUpdate, qValue, twoActions, Fintype.univ_bool]

/-- A policy greedy for the optimal action values is optimal. -/
example (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (hπ : ∀ s a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s (π s)) (s : S) :
    policyValue M γ hM hγ0 hγ1 π s = optimalValue M γ hM hγ0 hγ1 s := by
  have h := MDP.optimalValue_sub_policyValue_le_of_greedy hM hγ0 hγ1 (β := 0)
    (fun s a => by simp) hπ s
  simp only [mul_zero, zero_div] at h
  linarith [h.1, h.2]

end CSLibExtTest.InPlaceValueIteration
