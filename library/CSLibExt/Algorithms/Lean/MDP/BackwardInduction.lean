/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyOptimality
public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizon

/-!
# Finite-horizon backward induction over history-dependent policies

Over a finite horizon, neither history nor randomization helps: an optimal policy of a finite
Markov decision process is computed backwards from the horizon, one step at a time, and it is
deterministic and Markov. This module states this for the history-dependent randomized policies
of `HistoryPolicy` and their trajectory laws, with discount $1$.

* `backwardQ`: the backward action values $Q_h$, zero from the horizon on
  (`backwardQ_of_le`), with the recursion `backwardQ_of_lt` and their maxima the finite-horizon
  values (`sup_backwardQ`).
* `HistoryPolicy.backwardGreedy`: the backward-recursion greedy policy, a deterministic Markov
  policy, read as a history-dependent policy through `HistoryPolicy.ofMarkov`, which maximizes
  $Q_h$ (`HistoryPolicy.backwardQ_backwardGreedy`).
* `HistoryPolicy.totalReward`: the expected total reward of the first $H$ stages.
* `HistoryPolicy.totalReward_le`: no history-dependent randomized policy earns more than
  $\max_a Q_0(s, a)$.
* `HistoryPolicy.totalReward_ofMarkov`: every Markov policy maximizing $Q_h$ at each time earns
  exactly that.
* `HistoryPolicy.isGreatest_totalReward`, `HistoryPolicy.iSup_totalReward`: the supremum over
  history-dependent randomized policies is $\max_a Q_0(s, a)$, and it is attained.

**Reading.** The upper bound is `HistoryPolicy.sum_range_discountedReward_add_le_valueIteration`
with discount $1$ and terminal value $0$. For a policy that maximizes $Q_h$, the same stage-by-stage
step holds with equality: the expected reward of stage $t$ plus the expected value of the
last $H - t - 1$ stages at the next state is the expected value of the last $H - t$
stages at the current state.

## References

* L. Kallenberg, Markov Decision Processes, lecture notes, University of Leiden (2013).
* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, Reinforcement Learning: Theory and
  Algorithms, working draft (2026).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

open Finset

variable {S A : Type u} [Fintype S] [Fintype A] [Nonempty A]

/-- **For a Markov decision process with finitely many states, a nonempty finite set of actions and
a horizon $H$, the backward action values are $Q_h = 0$ for $h \ge H$ and, for $h < H$,
$Q_h(s, a) = r(s, a) + \sum_{s'} P(s' \mid s, a)\, V_{H-h-1}(s')$, where $V_k$ is the $k$-step
finite-horizon value with discount $1$.**

Source: in substance, L. Kallenberg, Markov Decision Processes, lecture notes, University of Leiden
(2013), Section 2.2, Theorem 2.1; A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun,
Reinforcement Learning: Theory and Algorithms, working draft (2026), Section 1.2, Theorem 1.9.
Introduced here as notation. -/
noncomputable def backwardQ (M : MDP S A ℝ) (H h : ℕ) (s : S) (a : A) : ℝ :=
  if h < H then qValue M 1 (FiniteHorizon.finiteHorizonValue M 1 (H - h - 1)) s a else 0

/-- **For a Markov decision process with finitely many states, a nonempty finite set of actions and
a horizon $H$, the backward action values vanish from the horizon on: $Q_h(s, a) = 0$ for
$h \ge H$.**

Source: derived here. -/
theorem backwardQ_of_le (M : MDP S A ℝ) {H h : ℕ} (hh : H ≤ h) (s : S) (a : A) :
    backwardQ M H h s a = 0 := by
  rw [backwardQ, ite_eq_right (not_lt.2 hh)]

/-- **For a Markov decision process with finitely many states, a nonempty finite set of actions and
a horizon $H$, for every $h \le H$ and every state $s$, $\max_a Q_h(s, a)$ is the $(H - h)$-step
finite-horizon value of $s$ with discount $1$.**

Source: derived here. -/
theorem sup_backwardQ (M : MDP S A ℝ) {H h : ℕ} (hh : h ≤ H) (s : S) :
    univ.sup' univ_nonempty (backwardQ M H h s) =
      FiniteHorizon.finiteHorizonValue M 1 (H - h) s := by
  rcases hh.lt_or_eq with hlt | rfl
  · obtain ⟨k, hk⟩ : ∃ k, H - h = k + 1 := ⟨H - h - 1, by omega⟩
    have hq : backwardQ M H h s = qValue M 1 (FiniteHorizon.finiteHorizonValue M 1 k) s := by
      funext a
      rw [backwardQ, ite_eq_left hlt, show H - h - 1 = k by omega]
    rw [hq, hk, FiniteHorizon.finiteHorizonValue_succ]
    rfl
  · have hq : backwardQ M h h s = fun _ => 0 := funext fun a => backwardQ_of_le M le_rfl s a
    rw [hq, Nat.sub_self, FiniteHorizon.finiteHorizonValue_zero]
    exact sup'_const _ _

/-- **For a Markov decision process with finitely many states, a nonempty finite set of actions and
a horizon $H$, for every $h < H$,
$Q_h(s, a) = r(s, a) + \sum_{s'} P(s' \mid s, a) \max_{a'} Q_{h+1}(s', a')$.**

Source: derived here. -/
theorem backwardQ_of_lt (M : MDP S A ℝ) {H h : ℕ} (hh : h < H) (s : S) (a : A) :
    backwardQ M H h s a =
      M.reward s a + ∑ s', M.prob s a s' * univ.sup' univ_nonempty (backwardQ M H (h + 1) s') := by
  rw [backwardQ, ite_eq_left hh, qValue, one_mul]
  congr 1
  refine sum_congr rfl fun s' _ => ?_
  rw [sup_backwardQ M hh, show H - (h + 1) = H - h - 1 by omega]

namespace HistoryPolicy

/-- **For a Markov decision process with finitely many states, a nonempty finite set of actions and
a horizon $H$, the backward-recursion greedy policy takes at time $h$ in state $s$ the action of the
finite-horizon greedy policy with $H - h$ steps to go.**

Source: introduced here as notation. -/
noncomputable def backwardGreedy (M : MDP S A ℝ) (H : ℕ) (h : ℕ) (s : S) : A :=
  FiniteHorizon.finiteHorizonGreedy M 1 (H - h) s

/-- **For a Markov decision process with finitely many states, a nonempty finite set of actions and
a horizon $H$, at every time $h < H$ and every state $s$, the backward-recursion greedy policy takes
an action maximizing $Q_h(s, \cdot)$.**

Source: derived here. -/
theorem backwardQ_backwardGreedy (M : MDP S A ℝ) {H h : ℕ} (hh : h < H) (s : S) :
    backwardQ M H h s (backwardGreedy M H h s) = univ.sup' univ_nonempty (backwardQ M H h s) := by
  obtain ⟨k, hk⟩ : ∃ k, H - h = k + 1 := ⟨H - h - 1, by omega⟩
  have hq : backwardQ M H h s = qValue M 1 (FiniteHorizon.finiteHorizonValue M 1 k) s := by
    funext a
    rw [backwardQ, ite_eq_left hh, show H - h - 1 = k by omega]
  rw [hq, backwardGreedy, hk]
  exact qValue_greedy _ s

variable [DecidableEq S] (M : MDP S A ℝ) (hM : M.Stochastic)

/-- **For a stochastic Markov decision process with finitely many states and actions, a
history-dependent randomized policy $\pi$, an initial state $s_0$ and a horizon $H$, the expected
total reward is $\sum_{t < H} \mathbb E[r(s_t, a_t)]$, the expectations taken under the trajectory
law of $\pi$ from $s_0$.**

Source: introduced here as notation. -/
noncomputable def totalReward {available : S → Set A} (π : HistoryPolicy available) (s₀ : S)
    (H : ℕ) : ℝ :=
  ∑ t ∈ range H, expectedReward M hM π s₀ t

/-- **For a stochastic Markov decision process with finitely many states, a nonempty finite set of
actions and real rewards, and a horizon $H$, the expected total reward of every history-dependent
randomized policy, from every initial state $s$ and whatever its available actions, is at most
$\max_a Q_0(s, a)$.**

Source: in substance, L. Kallenberg, Markov Decision Processes, lecture notes, University of Leiden
(2013), Section 2.2, Theorem 2.1; A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun,
Reinforcement Learning: Theory and Algorithms, working draft (2026), Section 1.2, Theorem 1.9. -/
theorem totalReward_le {available : S → Set A} (π : HistoryPolicy available) (s₀ : S) (H : ℕ) :
    totalReward M hM π s₀ H ≤ univ.sup' univ_nonempty (backwardQ M H 0 s₀) := by
  have h := sum_range_discountedReward_add_le_valueIteration M hM π s₀ zero_le_one H (fun _ => 0)
  simp only [one_pow, one_mul, mul_zero, sum_const_zero, add_zero] at h
  rw [sup_backwardQ M (Nat.zero_le H), Nat.sub_zero]
  exact h

-- One stage of a Markov policy acting greedily for `V`: the expected reward plus the expected
-- value of `V` at the next state is the expected Bellman update of `V` at the current state.
private theorem expectedReward_add_ofMarkov (σ : ℕ → S → A) (s₀ : S) (N : ℕ) (V : S → ℝ)
    (hσ : ∀ s, qValue M 1 V s (σ N s) = bellman M 1 V s) :
    expectedReward M hM (ofMarkov σ) s₀ N +
        ∑ x : History S A (N + 1), (law M hM (ofMarkov σ) s₀ (N + 1) x).toReal *
          V (History.last (N + 1) x) =
      ∑ x : History S A N, (law M hM (ofMarkov σ) s₀ N x).toReal *
        bellman M 1 V (History.last N x) := by
  rw [expectedReward]
  change _ + ∑ p : History S A N × (A × S), (law M hM (ofMarkov σ) s₀ (N + 1) p).toReal *
    V p.2.2 = _
  rw [← sum_add_distrib]
  simp only [← mul_add]
  rw [sum_law_succ_mul M hM (ofMarkov σ) s₀ N fun x a s => M.reward (History.last N x) a + V s]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [sum_ofMarkov_actionLaw_mul, ← hσ, qValue, one_mul]
  simp only [mul_add, sum_add_distrib, ← sum_mul, hM.2, one_mul]

/-- **For a stochastic Markov decision process with finitely many states, a nonempty finite set of
actions and real rewards, and a horizon $H$, every deterministic Markov policy that at each time
$h < H$ and each state $s$ takes an action maximizing $Q_h(s, \cdot)$, with ties broken arbitrarily,
has expected total reward $\max_a Q_0(s, a)$ from every initial state $s$.**

Source: in substance, L. Kallenberg, Markov Decision Processes, lecture notes, University of Leiden
(2013), Section 2.2, Theorem 2.1; A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun,
Reinforcement Learning: Theory and Algorithms, working draft (2026), Section 1.2, Theorem 1.9. -/
theorem totalReward_ofMarkov {H : ℕ} (σ : ℕ → S → A)
    (hσ : ∀ h < H, ∀ s, backwardQ M H h s (σ h s) = univ.sup' univ_nonempty (backwardQ M H h s))
    (s₀ : S) :
    totalReward M hM (ofMarkov σ) s₀ H = univ.sup' univ_nonempty (backwardQ M H 0 s₀) := by
  rw [sup_backwardQ M (Nat.zero_le H), Nat.sub_zero]
  -- the stages run so far plus the expected value of the stages left
  have key : ∀ N ≤ H, ∑ t ∈ range N, expectedReward M hM (ofMarkov σ) s₀ t +
      ∑ x : History S A N, (law M hM (ofMarkov σ) s₀ N x).toReal *
        FiniteHorizon.finiteHorizonValue M 1 (H - N) (History.last N x) =
      FiniteHorizon.finiteHorizonValue M 1 H s₀ := by
    intro N
    induction N with
    | zero =>
      intro _
      rw [range_zero, sum_empty, zero_add, sum_law_zero_mul, Nat.sub_zero]
    | succ N ih =>
      intro hN
      have hlt : N < H := hN
      obtain ⟨k, hk⟩ : ∃ k, H - N = k + 1 := ⟨H - N - 1, by omega⟩
      have hk' : H - (N + 1) = k := by omega
      have hgreedy : ∀ s, qValue M 1 (FiniteHorizon.finiteHorizonValue M 1 k) s (σ N s) =
          bellman M 1 (FiniteHorizon.finiteHorizonValue M 1 k) s := fun s => by
        have h := hσ N hlt s
        rw [sup_backwardQ M hlt.le, backwardQ, ite_eq_left hlt, show H - N - 1 = k by omega,
          hk, FiniteHorizon.finiteHorizonValue_succ] at h
        exact h
      rw [sum_range_succ, add_assoc, hk', expectedReward_add_ofMarkov M hM σ s₀ N _ hgreedy,
        ← FiniteHorizon.finiteHorizonValue_succ, ← hk]
      exact ih hlt.le
  have h := key H le_rfl
  rw [Nat.sub_self, FiniteHorizon.finiteHorizonValue_zero] at h
  simpa only [totalReward, mul_zero, sum_const_zero, add_zero] using h

/-- **For a stochastic Markov decision process with finitely many states, a nonempty finite set of
actions and real rewards, and a horizon $H$, for every initial state $s$, the greatest expected
total reward of a history-dependent randomized policy, with every action available in every state,
is $\max_a Q_0(s, a)$, attained by the backward-recursion greedy policy.**

Source: in substance, L. Kallenberg, Markov Decision Processes, lecture notes, University of Leiden
(2013), Section 2.2, Theorem 2.1; A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun,
Reinforcement Learning: Theory and Algorithms, working draft (2026), Section 1.2, Theorem 1.9. -/
theorem isGreatest_totalReward (H : ℕ) (s₀ : S) :
    IsGreatest (Set.range fun π : HistoryPolicy (fun _ : S => (Set.univ : Set A)) =>
        totalReward M hM π s₀ H) (univ.sup' univ_nonempty (backwardQ M H 0 s₀)) :=
  ⟨⟨ofMarkov (backwardGreedy M H), totalReward_ofMarkov M hM _
      (fun _ hh s => backwardQ_backwardGreedy M hh s) s₀⟩,
    by rintro _ ⟨π, rfl⟩; exact totalReward_le M hM π s₀ H⟩

/-- **For a stochastic Markov decision process with finitely many states, a nonempty finite set of
actions and real rewards, and a horizon $H$, for every initial state $s$, the supremum of the
expected total reward over all history-dependent randomized policies, with every action available in
every state, is $\max_a Q_0(s, a)$.**

Source: in substance, L. Kallenberg, Markov Decision Processes, lecture notes, University of Leiden
(2013), Section 2.2, Theorem 2.1; A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun,
Reinforcement Learning: Theory and Algorithms, working draft (2026), Section 1.2, Theorem 1.9. -/
theorem iSup_totalReward (H : ℕ) (s₀ : S) :
    ⨆ π : HistoryPolicy (fun _ : S => (Set.univ : Set A)), totalReward M hM π s₀ H =
      univ.sup' univ_nonempty (backwardQ M H 0 s₀) :=
  (isGreatest_totalReward M hM H s₀).csSup_eq

end HistoryPolicy

end Cslib.Algorithms.Lean.MarkovDecision
