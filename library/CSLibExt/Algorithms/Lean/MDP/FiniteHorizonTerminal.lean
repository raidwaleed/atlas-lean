/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon
import Mathlib.Algebra.Order.Group.Finset

/-!
# Finite-horizon optimality with terminal values

For a finite Markov decision process with real rewards and a terminal (salvage)
value `g : S → ℝ`, the finite-horizon terminal value with `k` steps remaining is
`k` steps of the existing value iteration from `g`, `valueIteration M γ k g`; no
new backward-recursion value is defined. A nonstationary policy `π : ℕ → S → A`
(`π k s` is the action taken with `k` steps remaining) earns the terminal return
`finiteHorizonPolicyValueTerminal M γ g π`: `R 0 = g` and one `qValue` step at
the policy's action per additional step
(`finiteHorizonPolicyValueTerminal_zero`,
`finiteHorizonPolicyValueTerminal_succ`), agreeing with the existing
zero-terminal `finiteHorizonPolicyValue` when `g = 0`.

The terminal value is transported to an equivalent zero-terminal problem by
reward shaping. With the shaped reward
`r_g s a = r s a + γ * ∑ s', p s a s' * g s' - g s` and unchanged transition
probabilities (private `terminalShapedMDP`), value iteration from `g` is
pointwise `g` plus the shaped model's zero-terminal `finiteHorizonValue`, and
likewise for every policy return (private transport identities). These are
algebraic identities for every `γ` and every `M`, including non-stochastic `M`.
Domination and optimality for the terminal problem then follow from the existing
zero-terminal results on the shaped model: no policy beats
`valueIteration M γ k g`
(`finiteHorizonPolicyValueTerminal_le_valueIteration`), and one remaining-step
policy attains it at every horizon and state while dominating every competitor
(`exists_finiteHorizonTerminalOptimalPolicy`). No `γ < 1` is needed: the horizon
is finite.

## Main results

* `Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon.finiteHorizonPolicyValueTerminal`:
  terminal return of a nonstationary policy.
* `finiteHorizonPolicyValueTerminal_le_valueIteration`:
  the terminal value dominates every policy.
* `Cslib.Algorithms.Lean.MarkovDecision.FiniteHorizon.exists_finiteHorizonTerminalOptimalPolicy`:
  an optimal policy exists for the terminal-value problem.

## References

DP-001 source contract (finite-horizon optimality with terminal values).
Puterman, *Markov Decision Processes* (finite-horizon backward induction);
terminal-potential reward shaping. The zero-terminal optimality results
`finiteHorizonGreedy_value`, `finiteHorizonValue_ge_policy` and
`exists_finiteHorizonOptimalPolicy` are cited from
`CSLibExt/Algorithms/Lean/MDP/FiniteHorizon.lean`, not reproved.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace FiniteHorizon

/-- Terminal return of a nonstationary policy `π`, where `π k s` is the action
taken with `k` steps remaining in state `s` (contract C1). With `0` steps
remaining the return is the terminal value `g`; with `k + 1` steps remaining it
is one `qValue` step at the policy's action `π (k + 1) s`. Evaluating a given
policy needs no maximization, so the action type may be infinite. The optimal
terminal value needs no new definition: it is the existing
`valueIteration M γ k g`. -/
noncomputable def finiteHorizonPolicyValueTerminal {S A : Type*} [Fintype S]
    (M : MDP S A ℝ) (γ : ℝ) (g : S → ℝ) (π : ℕ → S → A) : ℕ → S → ℝ
  | 0 => g
  | k + 1 => fun s => qValue M γ (finiteHorizonPolicyValueTerminal M γ g π k) s (π (k + 1) s)

/-- Zero equation for the terminal policy return (contract C1): with `0` steps
remaining, the return is the terminal value. -/
theorem finiteHorizonPolicyValueTerminal_zero {S A : Type*} [Fintype S]
    (M : MDP S A ℝ) (γ : ℝ) (g : S → ℝ) (π : ℕ → S → A) :
    finiteHorizonPolicyValueTerminal M γ g π 0 = g := rfl

/-- Successor equation for the terminal policy return (contract C1): with
`k + 1` steps remaining, one `qValue` step at action `π (k + 1) s`. -/
theorem finiteHorizonPolicyValueTerminal_succ {S A : Type*} [Fintype S]
    (M : MDP S A ℝ) (γ : ℝ) (g : S → ℝ) (π : ℕ → S → A) (k : ℕ) :
    finiteHorizonPolicyValueTerminal M γ g π (k + 1)
      = fun s => qValue M γ (finiteHorizonPolicyValueTerminal M γ g π k) s (π (k + 1) s) := rfl

/-- The terminal policy return agrees with the existing zero-terminal
`finiteHorizonPolicyValue` when `g = 0` (contract C1). -/
theorem finiteHorizonPolicyValueTerminal_agrees_zero {S A : Type*} [Fintype S]
    (M : MDP S A ℝ) (γ : ℝ) (π : ℕ → S → A) :
    ∀ (k : ℕ) (s : S),
      finiteHorizonPolicyValueTerminal M γ (fun _ => 0) π k s
        = finiteHorizonPolicyValue M γ π k s := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => exact fun s => congrArg (fun V => qValue M γ V s (π (k + 1) s)) (funext ih)

/-- Terminal-potential shaped model (contract C2, proof-only): the shaped reward
`r_g s a = r s a + γ * ∑ s', p s a s' * g s' - g s` with unchanged transition
probabilities. Private: no public definition depends on it. -/
private def terminalShapedMDP {S A : Type*} [Fintype S]
    (M : MDP S A ℝ) (γ : ℝ) (g : S → ℝ) : MDP S A ℝ where
  reward := fun s a => M.reward s a + γ * (∑ s', M.prob s a s' * g s') - g s
  prob := M.prob

/-- Shaped `qValue` unfolds to the original `qValue` at `g + V` minus `g`. -/
private theorem terminalShaped_qValue {S A : Type*} [Fintype S]
    (M : MDP S A ℝ) (γ : ℝ) (g : S → ℝ) (V : S → ℝ) (s : S) (a : A) :
    qValue (terminalShapedMDP M γ g) γ V s a
      = qValue M γ (fun s' => g s' + V s') s a - g s := by
  unfold qValue terminalShapedMDP
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- Shaped Bellman update commutes with adding `g`. -/
private theorem terminalShaped_bellman {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A ℝ) (γ : ℝ) (g : S → ℝ) (V : S → ℝ) (s : S) :
    bellman M γ (fun s' => g s' + V s') s
      = g s + bellman (terminalShapedMDP M γ g) γ V s := by
  refine Eq.trans ?_ (Finset.add_sup' Finset.univ (qValue (terminalShapedMDP M γ g) γ V s) (g s)
    Finset.univ_nonempty).symm
  exact Finset.sup'_congr _ rfl fun a _ => by rw [terminalShaped_qValue, add_sub_cancel]

/-- Terminal-potential transport for value iteration (contract C2, proof-only
algebraic identity): for every `γ` and every `M`, including non-stochastic `M`,
value iteration from `g` is pointwise `g` plus the shaped model's existing
zero-terminal `finiteHorizonValue`. -/
private theorem terminalShaped_valueIteration {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (M : MDP S A ℝ) (γ : ℝ) (g : S → ℝ) :
    ∀ (k : ℕ) (s : S),
      valueIteration M γ k g s
        = g s + finiteHorizonValue (terminalShapedMDP M γ g) γ k s := by
  intro k
  induction k with
  | zero => exact fun s => (add_zero (g s)).symm
  | succ k ih =>
    intro s
    rw [valueIteration, Function.iterate_succ_apply', finiteHorizonValue_succ]
    exact (congrArg (bellman M γ · s) (funext ih)).trans (terminalShaped_bellman M γ g _ s)

/-- Terminal-potential transport for policy returns (contract C2, proof-only
algebraic identity): for every `γ`, every `M` (including non-stochastic `M`) and
every policy, the terminal return is pointwise `g` plus the shaped model's
existing zero-terminal policy value. -/
private theorem terminalShaped_policyReturn {S A : Type*} [Fintype S]
    (M : MDP S A ℝ) (γ : ℝ) (g : S → ℝ) (π : ℕ → S → A) :
    ∀ (k : ℕ) (s : S),
      finiteHorizonPolicyValueTerminal M γ g π k s
        = g s + finiteHorizonPolicyValue (terminalShapedMDP M γ g) γ π k s := by
  intro k
  induction k with
  | zero => exact fun s => (add_zero (g s)).symm
  | succ k ih =>
    intro s
    rw [finiteHorizonPolicyValueTerminal_succ, funext ih]
    exact sub_eq_iff_eq_add'.1 (terminalShaped_qValue M γ g _ s _).symm

/-- **Terminal value dominates every policy (contract C3).** For a stochastic MDP
and `0 ≤ γ`, no nonstationary policy's terminal return exceeds
`valueIteration M γ k g` at any horizon and state. Follows from the transport
identity (C2) and `finiteHorizonValue_ge_policy` on the shaped model. No
`γ < 1` is needed: the horizon is finite. -/
theorem finiteHorizonPolicyValueTerminal_le_valueIteration {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty A] (M : MDP S A ℝ) (γ : ℝ) (g : S → ℝ) (hM : M.Stochastic)
    (hγ : 0 ≤ γ) (π : ℕ → S → A) :
    ∀ (k : ℕ) (s : S),
      finiteHorizonPolicyValueTerminal M γ g π k s ≤ valueIteration M γ k g s := by
  intro k s
  rw [terminalShaped_policyReturn, terminalShaped_valueIteration]
  exact add_le_add_right (finiteHorizonValue_ge_policy (terminalShapedMDP M γ g) γ hM hγ π k s) _

/-- **An optimal policy exists for the terminal-value finite-horizon problem
(contract C4).** For a stochastic MDP and `0 ≤ γ`, one remaining-step policy
attains `valueIteration M γ k g` at every horizon and state and dominates every
competing policy. Follows from `finiteHorizonGreedy_value` /
`exists_finiteHorizonOptimalPolicy` on the shaped model. This is finite-horizon
optimality, not an infinite-horizon claim. -/
theorem exists_finiteHorizonTerminalOptimalPolicy {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (M : MDP S A ℝ) (γ : ℝ) (g : S → ℝ) (hM : M.Stochastic) (hγ : 0 ≤ γ) :
    ∃ π : ℕ → S → A,
      (∀ (k : ℕ) (s : S),
        finiteHorizonPolicyValueTerminal M γ g π k s = valueIteration M γ k g s) ∧
      ∀ (π' : ℕ → S → A) (k : ℕ) (s : S),
        finiteHorizonPolicyValueTerminal M γ g π' k s ≤ valueIteration M γ k g s := by
  obtain ⟨π, h_eq, _⟩ := exists_finiteHorizonOptimalPolicy (terminalShapedMDP M γ g) γ hM hγ
  exact ⟨π, fun k s => by
    rw [terminalShaped_policyReturn, terminalShaped_valueIteration, h_eq],
    finiteHorizonPolicyValueTerminal_le_valueIteration M γ g hM hγ⟩

end FiniteHorizon

end Cslib.Algorithms.Lean.MarkovDecision
