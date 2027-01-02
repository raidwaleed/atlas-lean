/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.KnownStateActionMDP
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess

/-!
# Known state-action MDPs are optimistic

An exploring agent plans in its known state-action MDP $M_K$: the pairs of a set $K$ keep the
rewards and transitions of $M$, and every other pair $(s, a)$ leads to a new state that pays
$(1 - \gamma) U(s, a)$ forever, for a table $U$. Planning in $M_K$ values an untried pair at
$U(s, a)$. When $U$ is at least the optimal action values of $M$, is planning in $M_K$
optimistic?

**Setting.** $M$ is a Markov decision process with finitely many states, a nonempty finite set of
actions, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and
sum to $1$ over $s'$; $0 \le \gamma < 1$; $U$ is a real function of the state-action pairs and $K$
a finite set of pairs. $V^*_M$ is the optimal value of $M$ and
$Q^*_M(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*_M(s')$ its optimal action value;
$V^*_{M_K}$ and $Q^*_{M_K}$ are those of $M_K$.

* `qValue_optimalValue_knownStateActionMDP_of_not_mem`: for $(s, a) \notin K$,
  $Q^*_{M_K}(s, a) = U(s, a)$.
* `qValue_optimalValue_knownStateActionMDP_mem_Icc`: for rewards of $M$ in $[0, 1]$ and
  $0 \le U \le 1/(1 - \gamma)$, $0 \le Q^*_{M_K}(s, a) \le 1/(1 - \gamma)$ at every state $s$ and
  action $a$ of $M$.
* `optimalValue_le_optimalValue_knownStateActionMDP`: if $Q^*_M \le U$ at every pair, then
  $V^*_M(s) \le V^*_{M_K}(s)$ at every state $s$ of $M$.
* `qValue_optimalValue_le_knownStateActionMDP`: if $Q^*_M \le U$ at every pair, then
  $Q^*_M(s, a) \le Q^*_{M_K}(s, a)$ at every state $s$ and action $a$ of $M$.
* `known_state_action_mdp_optimistic`: for rewards of $M$ in $[0, 1]$ and
  $0 \le U \le 1/(1 - \gamma)$, these statements together.

**Reading.** The bounds and the value outside $K$ hold for every base MDP $M$ with rewards in
$[0, 1]$, so also for one with estimated rewards and transition probabilities on the pairs of $K$.
The comparison needs the true $M$ and an optimistic $U$; it says nothing about the values of
policies other than the optimal ones.

## References

* [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC Analysis*
  (Section 3.2)][strehl2009pac]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
  {M : MDP S A ℝ} {γ : ℝ} {U : S → A → ℝ} {K : Finset (S × A)}

omit [DecidableEq S] [DecidableEq A] in
-- A function below its image under the Bellman operator lies below the optimal value.
private theorem le_optimalValue_of_le_bellman' {T : Type*} [Fintype T] {N : MDP T A ℝ}
    (hN : N.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {V : T → ℝ} (hV : V ≤ bellman N γ V) :
    V ≤ optimalValue N γ hN hγ0 hγ1 :=
  (le_policyValue_of_le_policyBellman hN hγ0 hγ1 _ (by rwa [policyBellman_greedy])).trans
    (policyValue_le_optimalValue hN hγ0 hγ1 _)

/-- **A pair outside the known set has its table value as optimal action value: let $M$ be a Markov
decision process with finitely many states, a nonempty finite set of actions, real rewards and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$, let $U$ be a real function of the state-action pairs and $K$ a finite set of
pairs. For every pair $(s, a) \notin K$, the optimal action value of the known state-action MDP
$M_K$ at $(s, a)$ is $Q^*_{M_K}(s, a) = U(s, a)$.**

Source: derived here. -/
theorem qValue_optimalValue_knownStateActionMDP_of_not_mem (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {s : S} {a : A} (h : (s, a) ∉ K) :
    qValue (knownStateActionMDP M γ U K) γ
      (optimalValue (knownStateActionMDP M γ U K) γ hM.knownStateActionMDP hγ0 hγ1) (.inl s) a =
        U s a := by
  rw [qValue_knownStateActionMDP_inl_of_not_mem M γ U K h,
    optimalValue_knownStateActionMDP_inr hM hγ0 hγ1]
  ring

/-- **Optimal action values of a known state-action MDP lie in $[0, 1/(1 - \gamma)]$: let $M$ be a
Markov decision process with finitely many states, a nonempty finite set of actions, rewards
$r(s, a) \in [0, 1]$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$
over $s'$, let $0 \le \gamma < 1$, let $U$ be a function of the state-action pairs with
$0 \le U(s, a) \le 1/(1 - \gamma)$ and $K$ a finite set of pairs. Then for every state $s$ and
action $a$ of $M$, the optimal action value of the known state-action MDP $M_K$ satisfies
$0 \le Q^*_{M_K}(s, a) \le 1/(1 - \gamma)$.**

Source: derived here, from the bound $0 \le V \le 1/(1 - \gamma)$ on the values of policies with
rewards in $[0, 1]$. -/
theorem qValue_optimalValue_knownStateActionMDP_mem_Icc (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1)
    (hU : ∀ s a, U s a ∈ Set.Icc 0 (1 / (1 - γ))) (s : S) (a : A) :
    qValue (knownStateActionMDP M γ U K) γ
      (optimalValue (knownStateActionMDP M γ U K) γ hM.knownStateActionMDP hγ0 hγ1) (.inl s) a ∈
        Set.Icc 0 (1 / (1 - γ)) := by
  have hN := hM.knownStateActionMDP (γ := γ) (Q := U) (K := K)
  set N := knownStateActionMDP M γ U K
  set V := optimalValue N γ hN hγ0 hγ1
  have hR : ∀ x b, N.reward x b ∈ Set.Icc (0 : ℝ) 1 := knownStateActionMDP_reward_mem_Icc hγ1 hr hU
  have hV : ∀ x, V x ∈ Set.Icc 0 (1 / (1 - γ)) := fun x => by
    have h := Simplex.stochValue_mem_Icc hN hγ0 hγ1 (fun y b => hR y b)
      (Simplex.StochasticPolicy.ofDet (greedy N γ V)) x
    rwa [Simplex.stochValue_ofDet, policyValue_greedy] at h
  refine ⟨add_nonneg (hR _ a).1 (mul_nonneg hγ0
    (Finset.sum_nonneg fun y _ => mul_nonneg (hN.1 _ _ _) (hV y).1)), ?_⟩
  calc qValue N γ V (.inl s) a ≤ bellman N γ V (.inl s) :=
        Finset.le_sup' (qValue N γ V (.inl s)) (Finset.mem_univ a)
    _ = V (.inl s) := congrFun (bellman_optimalValue hN hγ0 hγ1) _
    _ ≤ 1 / (1 - γ) := (hV _).2

/-- **Optimistic tables give optimistic values in the known state-action MDP: let $M$ be a Markov
decision process with finitely many states, a nonempty finite set of actions, real rewards and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$, let $U$ be a real function of the state-action pairs and $K$ a finite set of
pairs. Write $V^*_M$ for the optimal value of $M$,
$Q^*_M(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*_M(s')$ for its optimal action values, and
$V^*_{M_K}$ for the optimal value of the known state-action MDP $M_K$. If
$Q^*_M(s', a') \le U(s', a')$ for every pair $(s', a')$, then $V^*_M(s) \le V^*_{M_K}(s)$ for every
state $s$ of $M$.**

Source: derived here. The step is used in the analysis of [A. L. Strehl, L. Li and M. L. Littman,
*Reinforcement Learning in Finite MDPs: PAC Analysis* (Section 3.2, the proof of
Theorem 11)][strehl2009pac]. -/
theorem optimalValue_le_optimalValue_knownStateActionMDP (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hQU : ∀ s a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤ U s a) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s ≤
      optimalValue (knownStateActionMDP M γ U K) γ hM.knownStateActionMDP hγ0 hγ1 (.inl s) := by
  have hN := hM.knownStateActionMDP (γ := γ) (Q := U) (K := K)
  set V := optimalValue M γ hM hγ0 hγ1
  let W : KnownState S A K → ℝ := Sum.elim V fun p => U p.1.1 p.1.2
  have hW : W ≤ bellman (knownStateActionMDP M γ U K) γ W := by
    rintro (t | p)
    · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qValue M γ V t)
      have hVt : W (.inl t) = qValue M γ V t a :=
        (congrFun (bellman_optimalValue hM hγ0 hγ1) t).symm.trans ha
      refine hVt.le.trans (le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ a)))
      by_cases h : (t, a) ∈ K
      · rw [qValue_knownStateActionMDP_inl_of_mem M γ U K h]
        rfl
      · rw [qValue_knownStateActionMDP_inl_of_not_mem M γ U K h]
        calc qValue M γ V t a ≤ U t a := hQU t a
          _ = (1 - γ) * U t a + γ * W (.inr ⟨(t, a), h⟩) := by simp [W]; ring
    · obtain ⟨a⟩ := ‹Nonempty A›
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ a))
      rw [qValue_knownStateActionMDP_inr]
      simp only [W, Sum.elim_inr]
      linarith
  exact le_optimalValue_of_le_bellman' hN hγ0 hγ1 hW (.inl s)

/-- **Optimistic tables give optimistic action values in the known state-action MDP: let $M$ be a
Markov decision process with finitely many states, a nonempty finite set of actions, real rewards
and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$, let $U$ be a real function of the state-action pairs and $K$ a finite set of
pairs. Write $Q^*_M(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*_M(s')$ for the optimal action
values of $M$, with $V^*_M$ its optimal value, and $Q^*_{M_K}$ for those of the known state-action
MDP $M_K$. If $Q^*_M(s', a') \le U(s', a')$ for every pair $(s', a')$, then
$Q^*_M(s, a) \le Q^*_{M_K}(s, a)$ for every state $s$ and action $a$ of $M$.**

Source: derived here. The step is used in the analysis of [A. L. Strehl, L. Li and M. L. Littman,
*Reinforcement Learning in Finite MDPs: PAC Analysis* (Section 3.2, the proof of
Theorem 11)][strehl2009pac]. -/
theorem qValue_optimalValue_le_knownStateActionMDP (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hQU : ∀ s a, qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤ U s a) (s : S)
    (a : A) :
    qValue M γ (optimalValue M γ hM hγ0 hγ1) s a ≤
      qValue (knownStateActionMDP M γ U K) γ
        (optimalValue (knownStateActionMDP M γ U K) γ hM.knownStateActionMDP hγ0 hγ1)
        (.inl s) a := by
  by_cases h : (s, a) ∈ K
  · rw [qValue_knownStateActionMDP_inl_of_mem M γ U K h]
    exact qValue_mono hM hγ0
      (fun t => optimalValue_le_optimalValue_knownStateActionMDP hM hγ0 hγ1 hQU t) s a
  · rw [qValue_optimalValue_knownStateActionMDP_of_not_mem hM hγ0 hγ1 h]
    exact hQU s a

/-- **Known state-action MDPs are optimistic: for a Markov decision process $M$ with finitely many
states, a nonempty finite set of actions, rewards $r(s, a) \in [0, 1]$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, a discount $0 \le \gamma < 1$, a
function $U$ of the state-action pairs with $0 \le U(s, a) \le 1/(1 - \gamma)$ and a finite set $K$
of pairs, with $V^*_M$ and $Q^*_M$ the optimal value and action values of $M$ and $V^*_{M_K}$ and
$Q^*_{M_K}$ those of the known state-action MDP $M_K$ built from $U$, every state $s$ and action $a$
of $M$ satisfy $0 \le Q^*_{M_K}(s, a) \le 1/(1 - \gamma)$, with $Q^*_{M_K}(s, a) = U(s, a)$ if
$(s, a) \notin K$; and if moreover $Q^*_M(s', a') \le U(s', a')$ for every pair $(s', a')$, then
$Q^*_M(s, a) \le Q^*_{M_K}(s, a)$ and $V^*_M(s) \le V^*_{M_K}(s)$.**

Source: derived here. The second part is used in the analysis of [A. L. Strehl, L. Li and
M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC Analysis* (Section 3.2, the proof of
Theorem 11)][strehl2009pac]. -/
theorem known_state_action_mdp_optimistic (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) (hU : ∀ s a, U s a ∈ Set.Icc 0 (1 / (1 - γ)))
    (s : S) (a : A) :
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
  ⟨⟨qValue_optimalValue_knownStateActionMDP_mem_Icc hM hγ0 hγ1 hr hU s a,
      fun h => qValue_optimalValue_knownStateActionMDP_of_not_mem hM hγ0 hγ1 h⟩,
    fun hQU => ⟨qValue_optimalValue_le_knownStateActionMDP hM hγ0 hγ1 hQU s a,
      optimalValue_le_optimalValue_knownStateActionMDP hM hγ0 hγ1 hQU s⟩⟩

end Cslib.Algorithms.Lean.MarkovDecision
