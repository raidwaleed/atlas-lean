/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.KnownStateActionMDP
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.Algorithms.Lean.MDP.ValueIterationBounds

/-!
# Value bound for a known state-action MDP

The known state-action MDP $M_K$ of an exploring agent keeps the rewards and transitions of $M$ on
the pairs of a set $K$ and sends every other pair $(s, a)$ to a new state that pays
$(1 - \gamma) Q(s, a)$ forever, for a table $Q$. How large can its optimal values be at the states
of $M$, when the optimal values of $M$ are at most $V_{\max}$ and the table at most $c$?

**Setting.** $M$ is a Markov decision process with finitely many states, a nonempty finite set of
actions, rewards $r(s, a) \in [0, 1]$ and transition probabilities $T(s, a, s')$ that are
nonnegative and sum to $1$ over $s'$; $0 \le \gamma < 1$; $V^*_M$ is the optimal value of $M$ and
$V_{\max}$ a real number with $V^*_M \le V_{\max}$; $Q$ is a real table and $K$ a finite set of
pairs; $V^*_{M_K}$ is the optimal value of $M_K$.

* `optimalValue_knownStateActionMDP_le_add`: for every $c \ge 0$ with $Q \le c$,
  $V^*_{M_K}(s) \le V_{\max} + c$ at every state $s$ of $M$; in particular for
  $c = \max_{(s', a')} Q(s', a')$ when this maximum is nonnegative.
* `optimalValue_knownStateActionMDP_le_two_mul`: if $Q \le V_{\max}$, then
  $V^*_{M_K}(s) \le 2 V_{\max}$ at every state $s$ of $M$.

**Reading.** The new states contribute at most the table, and the known pairs at most the values of
$M$: the function equal to $V^*_M + c$ at the states of $M$ and to $Q(s, a)$ at the new state of
$(s, a)$ is not increased by the Bellman operator of $M_K$. The table need not be nonnegative for
the second bound. Nothing is claimed here about lower bounds on the values of $M_K$.

## References

* [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC Analysis*
  (Section 3.1, Lemma 9)][strehl2009pac]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
  {M : MDP S A ℝ} {γ : ℝ} {Q : S → A → ℝ} {K : Finset (S × A)}

omit [DecidableEq S] [DecidableEq A] in
-- With rewards in `[0, 1]`, the optimal value of a stochastic MDP is nonnegative.
private theorem optimalValue_nonneg_of_reward (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) (s : S) :
    0 ≤ optimalValue M γ hM hγ0 hγ1 s := by
  classical
  have h := Simplex.stochValue_mem_Icc hM hγ0 hγ1 (fun y b => hr y b)
    (Simplex.StochasticPolicy.ofDet (greedy M γ (optimalValue M γ hM hγ0 hγ1))) s
  rw [Simplex.stochValue_ofDet, policyValue_greedy] at h
  exact h.1

/-- **Value bound for a known state-action MDP: let $M$ be a Markov decision process with finitely
many states, a nonempty finite set of actions, rewards $r(s, a) \in [0, 1]$ and transition
probabilities $T(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$,
let $V^*_M$ be the optimal value of $M$ and $V_{\max}$ a real number with $V^*_M(s) \le V_{\max}$
for every state $s$. Let $Q$ be a real function of the state-action pairs, $c \ge 0$ a real number
with $Q(s', a') \le c$ for every pair, for instance $c = \max_{(s', a')} Q(s', a')$ when it is
nonnegative, and $K$ a finite set of pairs. Then the optimal value of the known state-action MDP
$M_K$ satisfies $V^*_{M_K}(s) \le V_{\max} + c$ for every state $s$ of $M$.**

Source: in substance, Lemma 9 of [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning
in Finite MDPs: PAC Analysis* (Section 3.1)][strehl2009pac]; written here for any upper bound
$c \ge 0$ of the table. -/
theorem optimalValue_knownStateActionMDP_le_add (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) {Vmax : ℝ}
    (hV : ∀ s, optimalValue M γ hM hγ0 hγ1 s ≤ Vmax) {c : ℝ} (hc : 0 ≤ c)
    (hQc : ∀ s a, Q s a ≤ c) (s : S) :
    optimalValue (knownStateActionMDP M γ Q K) γ hM.knownStateActionMDP hγ0 hγ1 (.inl s) ≤
      Vmax + c := by
  have hN := hM.knownStateActionMDP (γ := γ) (Q := Q) (K := K)
  set V := optimalValue M γ hM hγ0 hγ1
  let W : KnownState S A K → ℝ := Sum.elim (fun t => V t + c) fun p => Q p.1.1 p.1.2
  have hW : bellman (knownStateActionMDP M γ Q K) γ W ≤ W := by
    rintro (t | p)
    · refine Finset.sup'_le _ _ fun a _ => ?_
      by_cases h : (t, a) ∈ K
      · rw [qValue_knownStateActionMDP_inl_of_mem M γ Q K h]
        have hq : qValue M γ (W ∘ Sum.inl) t a = qValue M γ V t a + γ * c := by
          simp only [qValue, W, Function.comp_def, Sum.elim_inl, mul_add, Finset.sum_add_distrib,
            ← Finset.sum_mul, hM.2 t a, one_mul]
          ring
        have hle : qValue M γ V t a ≤ V t :=
          (Finset.le_sup' (qValue M γ V t) (Finset.mem_univ a)).trans_eq
            (congrFun (bellman_optimalValue hM hγ0 hγ1) t)
        rw [hq]
        simp only [W, Sum.elim_inl]
        nlinarith
      · rw [qValue_knownStateActionMDP_inl_of_not_mem M γ Q K h]
        simp only [W, Sum.elim_inl, Sum.elim_inr]
        linarith [hQc t a, optimalValue_nonneg_of_reward hM hγ0 hγ1 hr t]
    · refine Finset.sup'_le _ _ fun a _ => ?_
      rw [qValue_knownStateActionMDP_inr]
      simp only [W, Sum.elim_inr]
      linarith
  calc optimalValue (knownStateActionMDP M γ Q K) γ hN hγ0 hγ1 (.inl s) ≤ W (.inl s) :=
        optimalValue_le_of_bellman_le hN hγ0 hγ1 hW (.inl s)
    _ = V s + c := rfl
    _ ≤ Vmax + c := by linarith [hV s]

/-- **A table bounded by $V_{\max}$ gives the value bound $2 V_{\max}$: let $M$ be a Markov decision
process with finitely many states, a nonempty finite set of actions, rewards $r(s, a) \in [0, 1]$
and transition probabilities that are nonnegative and sum to $1$, let $0 \le \gamma < 1$, let
$V^*_M$ be the optimal value of $M$ and $V_{\max}$ a real number with $V^*_M(s) \le V_{\max}$ for
every state $s$. Let $Q$ be a real function of the state-action pairs with $Q(s', a') \le V_{\max}$
for every pair and $K$ a finite set of pairs. Then the optimal value of the known state-action MDP
$M_K$ satisfies $V^*_{M_K}(s) \le 2 V_{\max}$ for every state $s$ of $M$.**

Source: in substance, Lemma 9 of [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning
in Finite MDPs: PAC Analysis* (Section 3.1)][strehl2009pac], there for a table between $0$ and
$V_{\max}$. -/
theorem optimalValue_knownStateActionMDP_le_two_mul (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) {Vmax : ℝ}
    (hV : ∀ s, optimalValue M γ hM hγ0 hγ1 s ≤ Vmax) (hQ : ∀ s a, Q s a ≤ Vmax) (s : S) :
    optimalValue (knownStateActionMDP M γ Q K) γ hM.knownStateActionMDP hγ0 hγ1 (.inl s) ≤
      2 * Vmax := by
  have h0 : 0 ≤ Vmax := (optimalValue_nonneg_of_reward hM hγ0 hγ1 hr s).trans (hV s)
  have h := optimalValue_knownStateActionMDP_le_add (K := K) hM hγ0 hγ1 hr hV h0 hQ s
  linarith

/-- **Value bound for a known state-action MDP, with the maximum of the table: let $M$ be a Markov
decision process with a nonempty finite set of states, a nonempty finite set of actions, rewards
$r(s, a) \in [0, 1]$ and transition probabilities that are nonnegative and sum to $1$, let
$0 \le \gamma < 1$, let $V^*_M$ be the optimal value of $M$ and $V_{\max}$ a real number with
$V^*_M(s) \le V_{\max}$ for every state $s$. Let $Q$ be a real function of the state-action pairs
with $c = \max_{(s', a')} Q(s', a') \ge 0$, and $K$ a finite set of pairs. Then for every state $s$
of $M$ the optimal value of the known state-action MDP $M_K$ satisfies
$V^*_{M_K}(s) \le V_{\max} + c$, and $V^*_{M_K}(s) \le 2 V_{\max}$ when
$0 \le Q(s', a') \le V_{\max}$ for every pair.** The lower bound $0 \le Q$ in the second part is
part of the problem; the proof does not use it.

Source: in substance, Lemma 9 of [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning
in Finite MDPs: PAC Analysis* (Section 3.1)][strehl2009pac]. -/
theorem optimalValue_knownStateActionMDP_le_max_add [Nonempty S] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) {Vmax : ℝ}
    (hV : ∀ s, optimalValue M γ hM hγ0 hγ1 s ≤ Vmax)
    (hc : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun p : S × A => Q p.1 p.2) (s : S) :
    optimalValue (knownStateActionMDP M γ Q K) γ hM.knownStateActionMDP hγ0 hγ1 (.inl s) ≤
        Vmax + Finset.univ.sup' Finset.univ_nonempty (fun p : S × A => Q p.1 p.2) ∧
      ((∀ s a, 0 ≤ Q s a ∧ Q s a ≤ Vmax) →
        optimalValue (knownStateActionMDP M γ Q K) γ hM.knownStateActionMDP hγ0 hγ1 (.inl s) ≤
          2 * Vmax) :=
  ⟨optimalValue_knownStateActionMDP_le_add hM hγ0 hγ1 hr hV hc
      (fun s a => Finset.le_sup' (fun p : S × A => Q p.1 p.2) (Finset.mem_univ (s, a))) s,
    fun hQ => optimalValue_knownStateActionMDP_le_two_mul hM hγ0 hγ1 hr hV (fun s a => (hQ s a).2)
      s⟩

end Cslib.Algorithms.Lean.MarkovDecision
