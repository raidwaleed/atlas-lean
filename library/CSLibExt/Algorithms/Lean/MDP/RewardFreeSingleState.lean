/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.TabularEpisodicMDP

/-!
# The single-state hard family for reward-free exploration

The lower bound for reward-free exploration starts from episodic decision processes in which only
the transitions out of one state are unknown. For positive integers $n$ and $A$, the states are
$0, 1, \dots, 2n$ and the actions $1, \dots, A$; every episode starts at $0$. Action $a$ at $0$
leads to the state $s \in \{1, \dots, 2n\}$ with probability $q(s, a)$, and every state
$s \ge 1$ is absorbing. The reward $r_\nu$, for $\nu \in [0, 1]^{2n}$, pays $0$ at $0$ and
$\nu_s$ at $s \ge 1$, whatever the action. In the family, every $q(\cdot, a)$ is within $\eta/(2n)$
of the uniform law in each coordinate.

In Lean the states are `Fin (2 * n + 1)`, with `0` the start and `Fin.succ s` the state $s + 1$,
the actions are `Fin A`, and the coordinates of $\nu$ and $q(\cdot, a)$ are indexed by
`Fin (2 * n)`.

* `Cslib.Algorithms.Lean.MarkovDecision.RewardFreeSingleState.singleStateMDP`: the episodic
  decision process, the same at every stage.
* `Cslib.Algorithms.Lean.MarkovDecision.RewardFreeSingleState.IsHardFamily`: the condition
  $\lvert q(s, a) - 1/(2n) \rvert \le \eta/(2n)$.
* `Cslib.Algorithms.Lean.MarkovDecision.RewardFreeSingleState.singleStateMDP_values`: from $0$ at
  the first stage, a deterministic Markov policy that plays $a$ first has the value
  $(H - 1) \sum_s q(s, a) \nu_s$, and the optimal value is the largest of these over $a$.

## References

* C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, *Reward-Free Exploration for Reinforcement
  Learning*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020),
  PMLR 119, <https://proceedings.mlr.press/v119/jin20d.html>.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RewardFreeSingleState

open Finset CountableEpisodicMDP

variable {n A : ℕ}

/-- **Transitions of the single-state hard family. For natural numbers $n$ and $A$ and, for each
action $a$ among $A$ actions, a probability vector $q(\cdot, a)$ on $\{1, \dots, 2n\}$, the
transition from the state $0$ under the action $a$ leads to the state $s \ge 1$ with probability
$q(s, a)$, and every state $s \in \{1, \dots, 2n\}$ moves to itself with probability one under every
action.**

Source: C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, *Reward-Free Exploration for
Reinforcement Learning*, ICML 2020, PMLR 119, Section 4.1, in substance. -/
noncomputable def singleStateTrans (q : Fin A → PMF (Fin (2 * n))) (x : Fin (2 * n + 1))
    (a : Fin A) : PMF (Fin (2 * n + 1)) :=
  Fin.cases ((q a).map Fin.succ) (fun s ↦ PMF.pure s.succ) x

/-- **Rewards of the single-state hard family. For a natural number $n$ and a vector
$\nu \in \mathbb R^{2n}$, the reward $r_\nu$ on the states $0, 1, \dots, 2n$ pays $0$ at the state
$0$ and $\nu_s$ at the state $s \ge 1$, whatever the action.**

Source: C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, *Reward-Free Exploration for
Reinforcement Learning*, ICML 2020, PMLR 119, Section 4.1, in substance. -/
def singleStateReward (ν : Fin (2 * n) → ℝ) (x : Fin (2 * n + 1)) (_a : Fin A) : ℝ :=
  Fin.cases 0 ν x

/-- **The single-state hard family for reward-free exploration. For natural numbers $n$, $A$ and
$H$, probability vectors $q(\cdot, a)$ on $\{1, \dots, 2n\}$ for the actions $a$ among $A$
actions, and $\nu \in [0, 1]^{2n}$, the episodic decision process with horizon $H$, states
$0, 1, \dots, 2n$ and $A$ actions has at every stage the reward $r_\nu$ (zero at $0$, $\nu_s$ at
$s \ge 1$, whatever the action) and the transitions that lead from $0$ under the action $a$ to
$s \ge 1$ with probability $q(s, a)$ and keep every state $s \ge 1$ in place under every action.**

The constructor takes arbitrary probability vectors $q(\cdot, a)$; the bound of the family is
imposed separately, by the condition of transitions close to uniform. That the episodes start at the
state $0$ is a convention: the decision process itself carries no initial state. The planned text
takes $n \ge 1$, $A \ge 1$ and $H \ge 2$; the definition needs none of them. For $n = 0$ there is no
probability vector on the empty set, so no transitions exist when $A \ge 1$; for $A = 0$ there is no
action.

Source: C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, *Reward-Free Exploration for
Reinforcement Learning*, ICML 2020, PMLR 119, Section 4.1, in substance. -/
noncomputable def singleStateMDP (H : ℕ) (q : Fin A → PMF (Fin (2 * n))) (ν : Fin (2 * n) → ℝ)
    (hν : ∀ s, ν s ∈ Set.Icc (0 : ℝ) 1) : CountableEpisodicMDP (Fin (2 * n + 1)) (Fin A) H where
  reward _ := singleStateReward ν
  reward_mem_Icc _ x _ := by
    cases x using Fin.cases with
    | zero => simp [singleStateReward]
    | succ s => exact hν s
  trans _ := singleStateTrans q

/-- **Transitions close to uniform. For natural numbers $n$ and $A$, a real number $\eta$ and
probability vectors $q(\cdot, a)$ on $\{1, \dots, 2n\}$ for the actions $a$ among $A$ actions, the
transitions belong to the single-state hard family with parameter $\eta$ when
$\lvert q(s, a) - 1/(2n) \rvert \le \eta/(2n)$ for every $s$ and every $a$.**

The planned text takes $\eta > 0$; the definition allows every real $\eta$, and for $\eta < 0$ no
transitions belong to the family when $n \ge 1$ and $A \ge 1$.

Source: C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, *Reward-Free Exploration for
Reinforcement Learning*, ICML 2020, PMLR 119, Section 4.1, in substance. -/
def IsHardFamily (n : ℕ) (η : ℝ) (q : Fin A → PMF (Fin (2 * n))) : Prop :=
  ∀ s a, |(q a s).toReal - 1 / (2 * n)| ≤ η / (2 * n)

-- From `0`, the action `a` never stays at `0`.
private theorem trans_zero_zero (q : Fin A → PMF (Fin (2 * n))) (a : Fin A) :
    singleStateTrans q 0 a 0 = 0 := by
  simp only [singleStateTrans, Fin.cases_zero, PMF.map_apply]
  exact tsum_eq_zero_iff.2 fun b ↦ by simp [(Fin.succ_ne_zero b).symm]

-- From `0`, the action `a` leads to `s + 1` with probability `q(s, a)`.
private theorem trans_zero_succ (q : Fin A → PMF (Fin (2 * n))) (a : Fin A) (s : Fin (2 * n)) :
    singleStateTrans q 0 a s.succ = q a s := by
  simp only [singleStateTrans, Fin.cases_zero, PMF.map_apply, Fin.succ_inj]
  rw [tsum_eq_single s fun b hb ↦ by simp [Ne.symm hb]]
  simp

-- The states `s + 1` are absorbing.
private theorem trans_succ (q : Fin A → PMF (Fin (2 * n))) (a : Fin A) (s : Fin (2 * n))
    (y : Fin (2 * n + 1)) : singleStateTrans q s.succ a y = if y = s.succ then 1 else 0 := by
  simp only [singleStateTrans, Fin.cases_succ, PMF.pure_apply]
  congr

-- At an absorbing state the value of every policy is the reward times the remaining stages.
private theorem value_succ {H : ℕ} (q : Fin A → PMF (Fin (2 * n))) {ν : Fin (2 * n) → ℝ}
    (hν : ∀ s, ν s ∈ Set.Icc (0 : ℝ) 1) (π : Fin H → Fin (2 * n + 1) → Fin A)
    (h : Fin (H + 1)) (s : Fin (2 * n)) :
    (singleStateMDP H q ν hν).value π h s.succ = (H - h) * ν s := by
  induction h using Fin.reverseInduction with
  | last => simp [value_last]
  | cast h ih =>
    rw [value_castSucc, actionValue_eq]
    change singleStateReward ν s.succ (π h s.succ) +
      ∑ y, (singleStateTrans q s.succ (π h s.succ) y).toReal *
        (singleStateMDP H q ν hν).value π h.succ y = _
    rw [Finset.sum_eq_single s.succ (fun y _ hy ↦ by simp [trans_succ, hy]) (by simp), ih]
    simp only [trans_succ, ite_true, ENNReal.toReal_one, one_mul, singleStateReward,
      Fin.cases_succ, Fin.val_castSucc, Fin.val_succ]
    push_cast
    ring

/-- **Values in the single-state hard family. Let $n$, $A$ and $H \ge 1$ be natural numbers,
$q(\cdot, a)$ probability vectors on $\{1, \dots, 2n\}$ for the actions $a$ among $A$ actions,
$\nu \in [0, 1]^{2n}$, and $M$ the single-state hard family with horizon $H$, transitions $q$ and
reward $r_\nu$. Then, from the state $0$ at the first stage:**
1. **every deterministic Markov policy $\pi$ has the value
   $V_0^\pi(0) = (H - 1) \sum_s q(s, \pi_0(0)) \nu_s$;**
2. **the optimal value is $V_0^\star(0) = \sup_a (H - 1) \sum_s q(s, a) \nu_s$.**

For $A = 0$ the supremum over no action is $0$, as is the optimal value.

Source: derived here, for the family of C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu,
*Reward-Free Exploration for Reinforcement Learning*, ICML 2020, PMLR 119, Section 4.1. -/
theorem singleStateMDP_values {H : ℕ} (hH : 1 ≤ H) (q : Fin A → PMF (Fin (2 * n)))
    {ν : Fin (2 * n) → ℝ} (hν : ∀ s, ν s ∈ Set.Icc (0 : ℝ) 1) :
    (∀ π : Fin H → Fin (2 * n + 1) → Fin A,
      (singleStateMDP H q ν hν).value π 0 0 =
        (H - 1) * ∑ s, (q (π ⟨0, hH⟩ 0) s).toReal * ν s) ∧
    (singleStateMDP H q ν hν).optimalValue 0 0 =
      ⨆ a : Fin A, (H - 1) * ∑ s, (q a s).toReal * ν s := by
  have hval : ∀ π : Fin H → Fin (2 * n + 1) → Fin A,
      (singleStateMDP H q ν hν).value π 0 0 =
        (H - 1) * ∑ s, (q (π ⟨0, hH⟩ 0) s).toReal * ν s := by
    intro π
    have h0 : (0 : Fin (H + 1)) = (⟨0, hH⟩ : Fin H).castSucc := rfl
    rw [h0, value_castSucc, actionValue_eq]
    change singleStateReward ν 0 (π ⟨0, hH⟩ 0) +
      ∑ y, (singleStateTrans q 0 (π ⟨0, hH⟩ 0) y).toReal *
        (singleStateMDP H q ν hν).value π (⟨0, hH⟩ : Fin H).succ y = _
    rw [Fin.sum_univ_succ, trans_zero_zero, mul_sum]
    simp only [trans_zero_succ, value_succ q hν π, singleStateReward, Fin.cases_zero,
      ENNReal.toReal_zero, zero_mul, zero_add, Fin.succ_mk]
    refine sum_congr rfl fun s _ ↦ ?_
    push_cast
    ring
  refine ⟨hval, ?_⟩
  change (⨆ π : Fin H → Fin (2 * n + 1) → Fin A, (singleStateMDP H q ν hν).value π 0 0) = _
  simp_rw [hval]
  exact (Function.Surjective.iSup_comp (f := fun π : Fin H → Fin (2 * n + 1) → Fin A ↦
    π ⟨0, hH⟩ 0) (fun a ↦ ⟨fun _ _ ↦ a, rfl⟩) fun a ↦ (H - 1) * ∑ s, (q a s).toReal * ν s)

end Cslib.Algorithms.Lean.MarkovDecision.RewardFreeSingleState
