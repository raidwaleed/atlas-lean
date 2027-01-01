/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import CSLibExt.Algorithms.Lean.MDP.StochasticQBellman

/-!
# The Bellman optimality operator dominates the Bellman operators of policies

For a finite Markov decision process `M` with nonnegative transition values and a discount
`γ ≥ 0`, the Q-form Bellman optimality operator `T = qBellman M γ` and the Bellman operator
`T^π = stochQBellman M γ π` of a stochastic policy `π` compare as follows: a policy average of
`Q(x', ·)` never exceeds its maximum, so `T^π Q ≤ T Q`; the two are equal when every `π(· | x')`
is supported on maximizing actions of `Q(x', ·)`; and some policy attains `T Q` (the proof takes
a deterministic policy that picks a maximizing action in every state). So
`T Q = r + γ max_π P^π Q`, the maximum being taken at every pair and attained.

## Main statements

* `qBellman_eq_max_stochQBellman`: the comparison `T^π Q ≤ T Q`, the equality for policies
  supported on maximizing actions, and a policy attaining `T Q` at every pair.
* `expect_eq_qMax_iff`: a policy averages `Q(x, ·)` to its maximum exactly when it gives positive
  probability only to maximizing actions.

## References

* R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy
  Reinforcement Learning*, NIPS 2016, arXiv:1606.02647v2, Section 1, equation (2).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

omit [Fintype S] in
-- A policy average of `Q(x, ·)` is at most its maximum.
private theorem expect_le_qMax (π : StochasticPolicy S A) (Q : S × A → ℝ) (x : S) :
    π.expect Q x ≤ qMax Q x := by
  calc π.expect Q x = ∑ a, π.prob x a * Q (x, a) := rfl
    _ ≤ ∑ a, π.prob x a * qMax Q x := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun b => Q (x, b)) (Finset.mem_univ a))
          (π.prob_nonneg x a)
    _ = qMax Q x := by rw [← Finset.sum_mul, π.sum_prob, one_mul]

omit [Fintype S] in
-- A policy supported on maximizing actions of `Q(x, ·)` averages `Q(x, ·)` to its maximum.
private theorem expect_eq_qMax {π : StochasticPolicy S A} {Q : S × A → ℝ} {x : S}
    (hπ : ∀ a, π.prob x a ≠ 0 → Q (x, a) = qMax Q x) : π.expect Q x = qMax Q x := by
  calc π.expect Q x = ∑ a, π.prob x a * Q (x, a) := rfl
    _ = ∑ a, π.prob x a * qMax Q x := Finset.sum_congr rfl fun a _ => by
        by_cases h : π.prob x a = 0
        · rw [h, zero_mul, zero_mul]
        · rw [hπ a h]
    _ = qMax Q x := by rw [← Finset.sum_mul, π.sum_prob, one_mul]

omit [Fintype S] in
/-- **A policy averages a Q-function to its maximum exactly on maximizing actions.** Let $X$ be a
set of states, $A$ a finite nonempty set of actions, $Q : X \times A \to \mathbb{R}$ a function and
$\pi$ a stochastic policy. For every state $x$, the average $\sum_{a \in A} \pi(a \mid x)\, Q(x,a)$
equals $\max_{a \in A} Q(x,a)$ if and only if $Q(x,a) = \max_{a' \in A} Q(x,a')$ for every action
$a$ with $\pi(a \mid x) \ne 0$.

In Lean, the average is `π.expect Q x` and the maximum is `qMax Q x`.

Derived here. -/
theorem expect_eq_qMax_iff (π : StochasticPolicy S A) (Q : S × A → ℝ) (x : S) :
    π.expect Q x = qMax Q x ↔ ∀ a, π.prob x a ≠ 0 → Q (x, a) = qMax Q x := by
  refine ⟨fun eq a ha => ?_, fun h => expect_eq_qMax h⟩
  have gap : ∀ b ∈ Finset.univ, 0 ≤ π.prob x b * (qMax Q x - Q (x, b)) := fun b _ =>
    mul_nonneg (π.prob_nonneg x b)
      (sub_nonneg.2 (Finset.le_sup' (fun c => Q (x, c)) (Finset.mem_univ b)))
  have total : ∑ b, π.prob x b * (qMax Q x - Q (x, b)) = 0 := by
    calc ∑ b, π.prob x b * (qMax Q x - Q (x, b))
        = (∑ b, π.prob x b) * qMax Q x - ∑ b, π.prob x b * Q (x, b) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ => mul_sub _ _ _
      _ = qMax Q x - π.expect Q x := by rw [π.sum_prob, one_mul]; rfl
      _ = 0 := sub_eq_zero.2 eq.symm
  have zero := (Finset.sum_eq_zero_iff_of_nonneg gap).1 total a (Finset.mem_univ a)
  exact (sub_eq_zero.1 ((mul_eq_zero.1 zero).resolve_left ha)).symm

/-- **The Bellman optimality operator dominates the Bellman operators of policies.** Let $M$ be a
Markov decision process with a finite set of states $X$, a finite nonempty set of actions $A$, real
rewards $r(x,a)$ and nonnegative real transition values $P(x' \mid x,a)$, and let $\gamma \ge 0$.
For a Q-function $Q : X \times A \to \mathbb{R}$ let
$(TQ)(x,a) = r(x,a) + \gamma \sum_{x' \in X} P(x' \mid x,a) \max_{a' \in A} Q(x',a')$, and for a
stochastic policy $\pi$ let $T^\pi Q = r + \gamma P^\pi Q$. Then $T^\pi Q \le TQ$ at every pair for
every stochastic policy $\pi$, with equality when every $\pi(\cdot \mid x')$ is supported on the
maximizing actions of $Q(x', \cdot)$, and some stochastic policy $\pi$ has $T^\pi Q = TQ$; in this
sense $TQ = r + \gamma \max_\pi P^\pi Q$, the maximum being taken at every pair and attained.

In Lean, $T$ is `qBellman M γ`, $T^\pi$ is `stochQBellman M γ π`, $\max_{a'} Q(x', a')$ is
`qMax Q x'`, and the inequality between Q-functions holds at every pair. "Supported on the
maximizing actions" reads: `Q (x', a') = qMax Q x'` whenever `π.prob x' a' ≠ 0`. The declaration
assumes only that the transition values and $\gamma$ are nonnegative. The source's setting, with a
nonempty set of states, transition probabilities summing to $1$ over $x'$ and $0 \le \gamma < 1$, is
a special case.

Source: R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient
Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29
(NIPS 2016), arXiv:1606.02647v2, Section 1, equation (2), which writes the Bellman optimality
operator as $\mathcal{T} Q := r + \gamma \max_\pi P^\pi Q$. -/
theorem qBellman_eq_max_stochQBellman (hP : ∀ s a s', 0 ≤ M.prob s a s') (hγ : 0 ≤ γ)
    (Q : S × A → ℝ) :
    (∀ π : StochasticPolicy S A, stochQBellman M γ π Q ≤ qBellman M γ Q) ∧
      (∀ π : StochasticPolicy S A, (∀ x a, π.prob x a ≠ 0 → Q (x, a) = qMax Q x) →
        stochQBellman M γ π Q = qBellman M γ Q) ∧
      ∃ π : StochasticPolicy S A, stochQBellman M γ π Q = qBellman M γ Q := by
  have heq : ∀ π : StochasticPolicy S A, (∀ x a, π.prob x a ≠ 0 → Q (x, a) = qMax Q x) →
      stochQBellman M γ π Q = qBellman M γ Q := by
    intro π hπ
    funext p
    rw [stochQBellman_apply, qBellman]
    congr 1
    exact funext fun x => expect_eq_qMax (hπ x)
  refine ⟨fun π p => ?_, heq, ?_⟩
  · rw [stochQBellman_apply, qBellman]
    simp only [qValue]
    gcongr with x' _
    · exact hP _ _ _
    · exact expect_le_qMax π Q x'
  · classical
    choose σ hσ using fun x : S =>
      Finset.exists_mem_eq_sup' Finset.univ_nonempty fun b => Q (x, b)
    refine ⟨StochasticPolicy.ofDet fun x => σ x, heq _ fun x a ha => ?_⟩
    rw [StochasticPolicy.ofDet_prob] at ha
    split_ifs at ha with h
    · rw [h]
      exact (hσ x).2.symm
    · exact absurd rfl ha

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
