/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Data.Fintype.BigOperators

/-!
# Known state-action MDPs

An exploring agent trusts the rewards and transitions of the state-action pairs of a set $K$, and
has a table $Q$ of action estimates for the others. Its known state-action MDP $M_K$ keeps the
rewards and transitions of $M$ on the pairs of $K$, and sends every other pair $(s, a)$ to a new
state $z_{s,a}$ that pays $(1 - \gamma) Q(s, a)$ forever. What do the values of $M_K$ look like at
the new states and at the pairs outside $K$?

**Setting.** $M$ is a Markov decision process with states $X$, actions $B$, real rewards $r(s, a)$
and real transition probabilities $T(s, a, s')$, $\gamma$ is a real number, $Q$ a real function of
the state-action pairs and $K$ a finite set of pairs, possibly empty or all of $X \times B$.

* `KnownState`, `knownStateActionMDP`: the states $X \cup \{z_{s,a} : (s, a) \notin K\}$ and the
  known state-action MDP $M_K$ built from $M$, $\gamma$, $Q$ and $K$.
* `qValue_knownStateActionMDP_inl_of_mem`, `qValue_knownStateActionMDP_inl_of_not_mem`,
  `qValue_knownStateActionMDP_inr`: for finitely many states and actions, the action values of
  $M_K$ against any real function $V$ on its states: on a pair of $K$, those of $M$ against the
  restriction of $V$ to $X$; for $(s, a) \notin K$ and at $z_{s,a}$,
  $(1 - \gamma) Q(s, a) + \gamma V(z_{s,a})$.
* `MDP.Stochastic.knownStateActionMDP`: for finitely many states and actions, $M_K$ is stochastic
  when $M$ is.
* `knownStateActionMDP_reward_mem_Icc`: for rewards of $M$ in $[0, 1]$, $\gamma < 1$ and
  $0 \le Q \le 1/(1 - \gamma)$, every reward of $M_K$ lies in $[0, 1]$.
* `policyValue_knownStateActionMDP_inr`, `optimalValue_knownStateActionMDP_inr`: for finitely
  many states and actions, a stochastic $M$ and $0 \le \gamma < 1$, every deterministic stationary
  policy of $M_K$, and, with at least one action, the optimal value of $M_K$, have the value
  $Q(s, a)$ at $z_{s,a}$.

**Reading.** At $z_{s,a}$ every action pays $(1 - \gamma) Q(s, a)$ and stays, so the value there is
the solution $Q(s, a)$ of $v = (1 - \gamma) Q(s, a) + \gamma v$: the new state stands for the
estimate $Q(s, a)$ of the value of the pair. The rewards of $M_K$ lie in $[0, 1]$ when those of $M$
do and $0 \le Q \le 1/(1 - \gamma)$. Nothing is claimed here about how the values of $M_K$ at the
states of $M$ compare with those of $M$.

## References

* [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC Analysis*
  (Section 3)][strehl2009pac]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- **States of a known state-action MDP: for sets $X$ of states and $B$ of actions and a finite set
$K$ of state-action pairs, the states of the known state-action MDP are
$X \cup \{z_{s,a} : (s, a) \notin K\}$, the states of $X$ together with one new state $z_{s,a}$ for
each pair $(s, a)$ outside $K$.**

Source: the states of the known state-action MDP of [A. L. Strehl, L. Li and M. L. Littman,
*Reinforcement Learning in Finite MDPs: PAC Analysis* (Section 3)][strehl2009pac]; written here as
a disjoint union. -/
abbrev KnownState (S A : Type*) (K : Finset (S × A)) : Type _ := S ⊕ {p : S × A // p ∉ K}

/-- **Known state-action MDP: for a Markov decision process $M$ with states $X$, actions $B$, real
rewards $r(s, a)$ and real transition probabilities $T(s, a, s')$, a real number $\gamma$, a real
table $Q$ on the state-action pairs and a finite set $K$ of pairs, possibly empty or all of
$X \times B$, the known state-action MDP $M_K$ has the actions $B$ and the states
$X \cup \{z_{s,a} : (s, a) \notin K\}$; at a state $s \in X$, an action $a$ with $(s, a) \in K$ has
the reward $r(s, a)$, the transition probabilities $T(s, a, s')$ to the states $s' \in X$ and $0$ to
the new states; at $s \in X$, an action $a$ with $(s, a) \notin K$ has the reward
$(1 - \gamma) Q(s, a)$ and leads to $z_{s,a}$ with probability $1$; at $z_{s,a}$ every action has
the reward $(1 - \gamma) Q(s, a)$ and stays at $z_{s,a}$ with probability $1$.**

No condition is imposed on $M$, $\gamma$ or $Q$. For a finite Markov decision process with
nonempty state and action sets, rewards in $[0, 1]$ and transition probabilities that are
nonnegative and sum to $1$, and for $0 \le \gamma < 1$, this is the known state-action MDP of the
exploration analysis; its rewards lie in $[0, 1]$ when $0 \le Q \le 1/(1 - \gamma)$.

Source: the known state-action MDP of [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement
Learning in Finite MDPs: PAC Analysis* (Section 3)][strehl2009pac], built there from the action
values of an algorithm; written here for any real table $Q$. -/
def knownStateActionMDP (M : MDP S A ℝ) (γ : ℝ) (Q : S → A → ℝ) (K : Finset (S × A)) :
    MDP (KnownState S A K) A ℝ where
  reward x a := match x with
    | .inl s => if (s, a) ∈ K then M.reward s a else (1 - γ) * Q s a
    | .inr p => (1 - γ) * Q p.1.1 p.1.2
  prob x a y := match x, y with
    | .inl s, .inl s' => if (s, a) ∈ K then M.prob s a s' else 0
    | .inl s, .inr p => if p.1 = (s, a) then 1 else 0
    | .inr p, .inr q => if q = p then 1 else 0
    | .inr _, .inl _ => 0

section Basic

variable (M : MDP S A ℝ) (γ : ℝ) (Q : S → A → ℝ) (K : Finset (S × A))

-- The reward of a pair of the base MDP in the known state-action MDP.
private theorem knownStateActionMDP_reward_inl (s : S) (a : A) :
    (knownStateActionMDP M γ Q K).reward (.inl s) a =
      if (s, a) ∈ K then M.reward s a else (1 - γ) * Q s a := rfl

-- The reward at a new state.
private theorem knownStateActionMDP_reward_inr (p : {p : S × A // p ∉ K}) (a : A) :
    (knownStateActionMDP M γ Q K).reward (.inr p) a = (1 - γ) * Q p.1.1 p.1.2 := rfl

-- The transition probabilities between states of the base MDP.
private theorem knownStateActionMDP_prob_inl_inl (s : S) (a : A) (s' : S) :
    (knownStateActionMDP M γ Q K).prob (.inl s) a (.inl s') =
      if (s, a) ∈ K then M.prob s a s' else 0 := rfl

-- The transition probabilities from a state of the base MDP to a new state.
private theorem knownStateActionMDP_prob_inl_inr (s : S) (a : A) (p : {p : S × A // p ∉ K}) :
    (knownStateActionMDP M γ Q K).prob (.inl s) a (.inr p) = if p.1 = (s, a) then 1 else 0 := rfl

-- The transition probabilities between new states.
private theorem knownStateActionMDP_prob_inr_inr (p q : {p : S × A // p ∉ K}) (a : A) :
    (knownStateActionMDP M γ Q K).prob (.inr p) a (.inr q) = if q = p then 1 else 0 := rfl

-- A new state never leads back to a state of the base MDP.
private theorem knownStateActionMDP_prob_inr_inl (p : {p : S × A // p ∉ K}) (a : A) (s' : S) :
    (knownStateActionMDP M γ Q K).prob (.inr p) a (.inl s') = 0 := rfl

variable [Fintype S] [Fintype A]

/-- **Action values of a known state-action MDP on the known pairs: for a Markov decision process
$M$ with finitely many states and actions, real rewards $r(s, a)$ and real transition probabilities
$T(s, a, s')$, a real number $\gamma$, a real table $Q$, a finite set $K$ of pairs, a pair
$(s, a) \in K$ and a real function $V$ on the states of the known state-action MDP $M_K$, the action
value of $(s, a)$ in $M_K$ against $V$ is $r(s, a) + \gamma \sum_{s'} T(s, a, s') V(s')$, the action
value of $(s, a)$ in $M$ against the restriction of $V$ to the states of $M$.**

Source: derived here. -/
theorem qValue_knownStateActionMDP_inl_of_mem {s : S} {a : A} (h : (s, a) ∈ K)
    (V : KnownState S A K → ℝ) :
    qValue (knownStateActionMDP M γ Q K) γ V (.inl s) a = qValue M γ (V ∘ Sum.inl) s a := by
  have h0 : ∀ p : {p : S × A // p ∉ K}, p.1 ≠ (s, a) := fun p he => p.2 (he ▸ h)
  simp [qValue, Fintype.sum_sum_type, knownStateActionMDP_reward_inl,
    knownStateActionMDP_prob_inl_inl, knownStateActionMDP_prob_inl_inr, h, h0]

/-- **Action values of a known state-action MDP outside the known pairs: for a Markov decision
process $M$ with finitely many states and actions, real rewards and real transition probabilities, a
real number $\gamma$, a real table $Q$, a finite set $K$ of pairs, a pair $(s, a) \notin K$ and a
real function $V$ on the states of the known state-action MDP $M_K$, the action value of $(s, a)$ in
$M_K$ against $V$ is $(1 - \gamma) Q(s, a) + \gamma V(z_{s,a})$.**

Source: derived here. -/
theorem qValue_knownStateActionMDP_inl_of_not_mem {s : S} {a : A} (h : (s, a) ∉ K)
    (V : KnownState S A K → ℝ) :
    qValue (knownStateActionMDP M γ Q K) γ V (.inl s) a =
      (1 - γ) * Q s a + γ * V (.inr ⟨(s, a), h⟩) := by
  have hsum : ∑ p : {p : S × A // p ∉ K}, (if p.1 = (s, a) then (1 : ℝ) else 0) * V (.inr p) =
      V (.inr ⟨(s, a), h⟩) := by
    rw [Fintype.sum_eq_single ⟨(s, a), h⟩]
    · simp
    · intro p hp
      have : p.1 ≠ (s, a) := fun he => hp (Subtype.ext he)
      simp [this]
  simp only [qValue, Fintype.sum_sum_type, knownStateActionMDP_reward_inl,
    knownStateActionMDP_prob_inl_inl, knownStateActionMDP_prob_inl_inr, ite_eq_right h, zero_mul,
    Finset.sum_const_zero, zero_add, hsum]

/-- **Action values of a known state-action MDP at its new states: for a Markov decision process $M$
with finitely many states and actions, real rewards and real transition probabilities, a real number
$\gamma$, a real table $Q$, a finite set $K$ of pairs, a pair $(s, a) \notin K$, an action $b$ and a
real function $V$ on the states of the known state-action MDP $M_K$, the action value of $b$ at the
new state $z_{s,a}$ in $M_K$ against $V$ is $(1 - \gamma) Q(s, a) + \gamma V(z_{s,a})$.**

Source: derived here. -/
theorem qValue_knownStateActionMDP_inr (p : {p : S × A // p ∉ K}) (b : A)
    (V : KnownState S A K → ℝ) :
    qValue (knownStateActionMDP M γ Q K) γ V (.inr p) b =
      (1 - γ) * Q p.1.1 p.1.2 + γ * V (.inr p) := by
  have hsum : ∑ q : {p : S × A // p ∉ K}, (if q = p then (1 : ℝ) else 0) * V (.inr q) =
      V (.inr p) := by
    rw [Fintype.sum_eq_single p] <;> simp +contextual
  simp only [qValue, Fintype.sum_sum_type, knownStateActionMDP_reward_inr,
    knownStateActionMDP_prob_inr_inl, knownStateActionMDP_prob_inr_inr, zero_mul,
    Finset.sum_const_zero, zero_add, hsum]

end Basic

variable {M : MDP S A ℝ} {γ : ℝ} {Q : S → A → ℝ} {K : Finset (S × A)}

/-- **Rewards of a known state-action MDP lie in $[0, 1]$ for a bounded table: for a Markov decision
process $M$ with rewards $r(s, a) \in [0, 1]$, a real number $\gamma < 1$, a table $Q$ with
$0 \le Q(s, a) \le 1/(1 - \gamma)$ for every pair and a finite set $K$ of pairs, every reward of the
known state-action MDP $M_K$, at every state and for every action, lies in $[0, 1]$.**

Source: derived here. -/
theorem knownStateActionMDP_reward_mem_Icc (hγ1 : γ < 1)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) (hQ : ∀ s a, Q s a ∈ Set.Icc 0 (1 / (1 - γ)))
    (x : KnownState S A K) (a : A) :
    (knownStateActionMDP M γ Q K).reward x a ∈ Set.Icc (0 : ℝ) 1 := by
  have hγ : 0 < 1 - γ := sub_pos.2 hγ1
  have hu : ∀ s a, (1 - γ) * Q s a ∈ Set.Icc (0 : ℝ) 1 := fun s a =>
    ⟨mul_nonneg hγ.le (hQ s a).1, by
      have := mul_le_mul_of_nonneg_left (hQ s a).2 hγ.le
      rwa [mul_one_div_cancel hγ.ne'] at this⟩
  rcases x with s | p
  · rw [knownStateActionMDP_reward_inl]
    split_ifs
    exacts [hr s a, hu s a]
  · exact hu _ _

variable [Fintype S] [Fintype A]

/-- **The known state-action MDP of a stochastic MDP is stochastic: for a Markov decision process
$M$ with finitely many states and actions, real rewards and transition probabilities $T(s, a, s')$
that are nonnegative and sum to $1$ over $s'$, a real number $\gamma$, a real table $Q$ and a finite
set $K$ of pairs, the transition probabilities of the known state-action MDP $M_K$ are nonnegative
and sum to $1$ over the next state, at every state of $M_K$ and for every action.**

Source: derived here. -/
theorem MDP.Stochastic.knownStateActionMDP (hM : M.Stochastic) :
    (knownStateActionMDP M γ Q K).Stochastic := by
  refine ⟨?_, ?_⟩
  · rintro (s | p) a (s' | q)
    · rw [knownStateActionMDP_prob_inl_inl]
      split_ifs
      exacts [hM.1 s a s', le_rfl]
    · rw [knownStateActionMDP_prob_inl_inr]
      split_ifs <;> norm_num
    · exact le_rfl
    · rw [knownStateActionMDP_prob_inr_inr]
      split_ifs <;> norm_num
  · rintro (s | p) a
    · rw [Fintype.sum_sum_type]
      simp only [knownStateActionMDP_prob_inl_inl, knownStateActionMDP_prob_inl_inr]
      by_cases h : (s, a) ∈ K
      · have h0 : ∀ p : {p : S × A // p ∉ K}, p.1 ≠ (s, a) := fun p he => p.2 (he ▸ h)
        simp [h, h0, hM.2 s a]
      · rw [Fintype.sum_eq_single ⟨(s, a), h⟩
          fun p hp => ite_eq_right fun he => hp (Subtype.ext he)]
        simp [h]
    · rw [Fintype.sum_sum_type]
      simp [knownStateActionMDP_prob_inr_inl, knownStateActionMDP_prob_inr_inr]

/-- **Every policy has the value $Q(s, a)$ at a new state: for a Markov decision process $M$ with
finitely many states and actions, real rewards and transition probabilities that are nonnegative and
sum to $1$, a discount $0 \le \gamma < 1$, a real table $Q$, a finite set $K$ of pairs, a
deterministic stationary policy $\pi$ of the known state-action MDP $M_K$ and a pair
$(s, a) \notin K$, the value of $\pi$ in $M_K$ at the new state $z_{s,a}$ is $Q(s, a)$.**

Source: derived here. -/
theorem policyValue_knownStateActionMDP_inr (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : KnownState S A K → A) (p : {p : S × A // p ∉ K}) :
    policyValue (knownStateActionMDP M γ Q K) γ hM.knownStateActionMDP hγ0 hγ1 π (.inr p) =
      Q p.1.1 p.1.2 := by
  have h := congrFun (policyBellman_policyValue (hM.knownStateActionMDP (γ := γ) (Q := Q)
    (K := K)) hγ0 hγ1 π) (.inr p)
  rw [policyBellman, qValue_knownStateActionMDP_inr] at h
  have hγ : 0 < 1 - γ := sub_pos.2 hγ1
  exact mul_left_cancel₀ hγ.ne' (by linarith)

/-- **The optimal value at a new state is $Q(s, a)$: for a Markov decision process $M$ with finitely
many states, a nonempty finite set of actions, real rewards and transition probabilities that are
nonnegative and sum to $1$, a discount $0 \le \gamma < 1$, a real table $Q$, a finite set $K$ of
pairs and a pair $(s, a) \notin K$, the optimal value of the known state-action MDP $M_K$ at the new
state $z_{s,a}$ is $Q(s, a)$.**

Source: derived here. -/
theorem optimalValue_knownStateActionMDP_inr [Nonempty A] (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (p : {p : S × A // p ∉ K}) :
    optimalValue (knownStateActionMDP M γ Q K) γ hM.knownStateActionMDP hγ0 hγ1 (.inr p) =
      Q p.1.1 p.1.2 := by
  have h := congrFun (bellman_optimalValue (hM.knownStateActionMDP (γ := γ) (Q := Q) (K := K))
    hγ0 hγ1) (.inr p)
  simp only [bellman, qValue_knownStateActionMDP_inr, Finset.sup'_const] at h
  have hγ : 0 < 1 - γ := sub_pos.2 hγ1
  exact mul_left_cancel₀ hγ.ne' (by linarith)

end Cslib.Algorithms.Lean.MarkovDecision
