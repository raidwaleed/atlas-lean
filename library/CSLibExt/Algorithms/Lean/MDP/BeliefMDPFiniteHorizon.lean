/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BeliefUpdate
public import CSLibExt.Algorithms.Lean.MDP.PartiallyObservableBounds
public import CSLibExt.Algorithms.Lean.MDP.PointBasedValueIteration
import MathlibExt.Probability.FiniteProbability

/-!
# The belief MDP of a finite POMDP over a finite horizon

An agent that does not see the state loses nothing, over a finite horizon, by acting on its belief
alone: the best expected reward of a POMDP over all history-dependent randomized policies is the
value of the belief MDP, whose states are the beliefs, computed by backward induction, and a policy
that applies a backward-induction maximizer to the current belief attains it.

* `POMDP.beliefValue`: the $k$-step values $V_k$ of the belief MDP, by the planned recursion with
  the sum over the observations of positive predictive probability.
* `NoisierObservations.value` with discount $1$, the values $W_k$ of backward induction on vectors
  that are not normalized, and `POMDP.beliefQ`, their action values: $W_k$ is the iterate of
  `beliefBellman` with discount $1$ from the zero function (`POMDP.value_eq_iterate_beliefBellman`),
  both are positively homogeneous (`NoisierObservations.value_smul`, `POMDP.beliefQ_smul`), and
  they agree with the values of the belief MDP on nonnegative vectors (`POMDP.beliefValue_eq_value`,
  `POMDP.beliefQ_eq`).
* `POMDP.finiteHorizonValue_eq_sum`, `POMDP.historyWeight_succ`: the $H$-step value as the sum of
  the expected rewards of its steps through the weights `POMDP.historyWeight` of the
  action-observation histories, and the step of these weights.
* `POMDP.finiteHorizonValue_le_beliefValue`: no policy earns more than $V_H(b_0)$.
* `POMDP.beliefTrace`, `POMDP.greedyAction`, `POMDP.beliefGreedy`: the unnormalized belief of a
  history, and the policy that plays a maximizer of the action values at it. Along a history of
  positive mass, the normalized unnormalized belief, the current belief, is the belief $b_0$
  updated by $\tau$ at each step, each step with positive predictive probability
  (`POMDP.smul_beliefTrace_eq_beliefUpdate`), and the greedy action maximizes the action values of
  the belief MDP at it (`POMDP.greedyAction_beliefTrace_le`).
* `POMDP.finiteHorizonValue_beliefGreedy`, `POMDP.isGreatest_finiteHorizonValue`,
  `POMDP.iSup_finiteHorizonValue`: the greedy belief policy earns $V_H(b_0)$, so the supremum over
  all policies is $V_H(b_0)$ and it is attained.

**Reading.** The weight of a history with its final state is a nonnegative multiple of the
unnormalized belief of the history (`POMDP.historyWeight_eq_smul_beliefTrace`), and the potential
$\Phi_t = \sum_h W_{H-t}(\alpha_t(h))$ satisfies $\mathbb E[r_t] + \Phi_{t+1} \le \Phi_t$, with
equality for the greedy belief policy. Positive homogeneity turns $W_k$ of an unnormalized next
belief into $\Pr(o \mid b, a)\, V_k(\tau(b, a, o))$; observations of zero predictive probability
give the zero vector, and need no update.

## References

* L. P. Kaelbling, M. L. Littman and A. R. Cassandra, Planning and acting in partially observable
  stochastic domains, Artificial Intelligence 101 (1998) 99–134.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

open Finset MathlibExt.Probability

variable {S A O : Type u} [Fintype S] [Fintype A] [Fintype O] [Nonempty A]

namespace POMDP

/-! ### Values on beliefs -/

/-- **For a POMDP with finitely many states and observations and a nonempty finite set of actions,
the $k$-step values of the belief MDP are $V_0 = 0$ and $V_{k+1}(b) = \max_a Q_k(b, a)$ with
$Q_k(b, a) = \rho(b, a) + \sum_{o : \Pr(o \mid b, a) > 0} \Pr(o \mid b, a)\, V_k(\tau(b, a, o))$,
where $\rho(b, a) = \sum_s b(s)\, r(s, a)$ and $\tau$ is the belief update.**

Source: in substance, L. P. Kaelbling, M. L. Littman and A. R. Cassandra, Planning and acting in
partially observable stochastic domains, Artificial Intelligence 101 (1998) 99–134, Section 3.4.
Introduced here as notation. -/
noncomputable def beliefValue (M : POMDP S A O ℝ) : ℕ → (S → ℝ) → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun b => univ.sup' univ_nonempty fun a =>
      ∑ s, b s * M.reward s a + ∑ o, if h : 0 < M.predictiveProb b a o then
        M.predictiveProb b a o * beliefValue M k (M.beliefUpdate b a o h) else 0

/-- **For a POMDP with finitely many states and observations and a nonempty finite set of actions,
the unnormalized action value of $k$ steps to go at a real vector $b$ on the states and an
action $a$ is $\sum_s b(s)\, r(s, a) + \sum_o W_k(b_{a,o})$, where
$b_{a,o}(s') = \sum_s b(s) P(s' \mid s, a) Z(o \mid s', a)$ is the unnormalized next belief and
$W_k$ is the $k$-step value of backward induction with discount $1$ on the vectors that are not
normalized: $W_0 = 0$ and $W_{k+1}(b) = \max_a [\sum_s b(s)\, r(s, a) + \sum_o W_k(b_{a,o})]$.**

Source: introduced here as notation. -/
noncomputable def beliefQ (M : POMDP S A O ℝ) (k : ℕ) (b : S → ℝ) (a : A) : ℝ :=
  ∑ s, b s * M.reward s a +
    1 * ∑ o, NoisierObservations.value M 1 k (NoisierObservations.beliefStep M b a o)

/-- **For a POMDP with finitely many states and observations and a nonempty finite set of actions,
the $(k+1)$-step value $W_{k+1}(b)$ of backward induction with discount $1$ at every real vector
$b$ on the states is the maximum over the actions of the unnormalized action values of $k$
steps to go at $b$.**

Source: derived here. -/
theorem value_succ_eq_sup' (M : POMDP S A O ℝ) (k : ℕ) (b : S → ℝ) :
    NoisierObservations.value M 1 (k + 1) b = univ.sup' univ_nonempty (M.beliefQ k b) :=
  rfl

/-- **For a POMDP with finitely many states and observations and a nonempty finite set of actions,
the $k$-step values $W_k$ of backward induction with discount $1$ on the vectors that are not
normalized are the iterates from the zero function of the Bellman operator on these vectors with
discount $1$.**

Source: derived here. -/
theorem value_eq_iterate_beliefBellman (M : POMDP S A O ℝ) (k : ℕ) :
    NoisierObservations.value M 1 k = (beliefBellman M 1)^[k] fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext b
    have hstep : ∀ a o, NoisierObservations.beliefStep M b a o =
        fun y => M.obs a y o * ∑ s, b s * M.prob s a y := fun a o => by
      funext y
      simp only [NoisierObservations.beliefStep, mul_sum]
      exact sum_congr rfl fun s _ => by ring
    rw [value_succ_eq_sup']
    exact sup'_congr _ rfl fun a _ => by rw [beliefQ]; simp only [hstep]

/-- **For a POMDP with finitely many states and observations and a nonempty finite set of actions,
the unnormalized action values are positively homogeneous in the vector: their value at $c\, b$ is
$c$ times their value at $b$ for every real $c \ge 0$.**

Source: derived here. -/
theorem beliefQ_smul (M : POMDP S A O ℝ) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (b : S → ℝ) (a : A) :
    M.beliefQ k (c • b) a = c * M.beliefQ k b a := by
  simp only [beliefQ, NoisierObservations.beliefStep_smul, NoisierObservations.value_smul M 1 k hc,
    Pi.smul_apply, smul_eq_mul, one_mul, mul_add, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun s _ => by ring) rfl

-- If the value of `k` stages on beliefs agrees with the unnormalized value on nonnegative
-- vectors, so do the action values of the next stage.
private theorem beliefQ_eq_of {M : POMDP S A O ℝ} (hM : M.Stochastic) {k : ℕ}
    (hk : ∀ b : S → ℝ, (∀ s, 0 ≤ b s) → M.beliefValue k b = NoisierObservations.value M 1 k b)
    {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (a : A) :
    M.beliefQ k b a = ∑ s, b s * M.reward s a + ∑ o, if h : 0 < M.predictiveProb b a o then
      M.predictiveProb b a o * M.beliefValue k (M.beliefUpdate b a o h) else 0 := by
  rw [beliefQ, one_mul]
  refine congrArg _ (sum_congr rfl fun o _ => ?_)
  split_ifs with h
  · rw [hk _ (POMDP.beliefUpdate_nonneg hM hb h), ← NoisierObservations.value_smul M 1 k h.le,
      ← beliefStep_eq_smul]
  · have h0 : M.predictiveProb b a o = 0 :=
      le_antisymm (not_lt.1 h) (POMDP.predictiveProb_nonneg hM hb a o)
    rw [beliefStep_eq_zero hM hb a o h0, ← zero_smul ℝ (0 : S → ℝ),
      NoisierObservations.value_smul M 1 k le_rfl, zero_mul]

/-- **For a stochastic POMDP with finitely many states and observations and a nonempty finite set of
actions, the $k$-step value of the belief MDP agrees, at every nonnegative vector on the states,
beliefs included, with the $k$-step value $W_k$ of backward induction with discount $1$ on the
vectors that are not normalized.**

Source: derived here. -/
theorem beliefValue_eq_value {M : POMDP S A O ℝ} (hM : M.Stochastic) :
    ∀ (k : ℕ) (b : S → ℝ), (∀ s, 0 ≤ b s) → M.beliefValue k b = NoisierObservations.value M 1 k b
  | 0, _, _ => rfl
  | k + 1, b, hb => by
    rw [value_succ_eq_sup', beliefValue]
    exact congrArg _ (funext fun a =>
      (beliefQ_eq_of hM (beliefValue_eq_value hM k) hb a).symm)

/-- **For a stochastic POMDP with finitely many states and observations and a nonempty finite set of
actions, at every nonnegative vector $b$ on the states, the unnormalized action value of $k$
steps to go of an action $a$ is
$\rho(b, a) + \sum_{o : \Pr(o \mid b, a) > 0} \Pr(o \mid b, a)\, V_k(\tau(b, a, o))$, the action
value of the belief MDP.**

Source: derived here. -/
theorem beliefQ_eq {M : POMDP S A O ℝ} (hM : M.Stochastic) (k : ℕ) {b : S → ℝ}
    (hb : ∀ s, 0 ≤ b s) (a : A) :
    M.beliefQ k b a = ∑ s, b s * M.reward s a + ∑ o, if h : 0 < M.predictiveProb b a o then
      M.predictiveProb b a o * M.beliefValue k (M.beliefUpdate b a o h) else 0 :=
  beliefQ_eq_of hM (beliefValue_eq_value hM k) hb a

/-! ### The trajectories, through the filter -/

omit [Nonempty A] in
-- The weights of the trajectories extending a trajectory sum to its weight.
private theorem sum_weight_succ {M : POMDP S A O ℝ} (hM : M.Stochastic) (b : S → ℝ)
    (π : ObsPolicy A O) (t : ℕ) (τ : Trajectory S A O t) :
    ∑ q : A × S × O, M.weight b π (t + 1) (τ, q) = M.weight b π t τ := by
  simp only [Fintype.sum_prod_type]
  change ∑ a, ∑ y, ∑ o, M.weight b π t τ * (π.actionLaw t (Trajectory.obsHistory t τ) a).toReal *
    M.prob (Trajectory.last t τ) a y * M.obs a y o = _
  simp only [← mul_sum, hM.2.2, mul_one, hM.1.2]
  rw [FiniteProbability.sum_toReal_eq_one, mul_one]

omit [Nonempty A] in
/-- **For a stochastic POMDP with finitely many states, actions and observations, every policy and
every real vector $b$ on the states, the $H$-step value is the sum over the steps $t < H$ of
$\sum_h \sum_s \alpha_t(h, s) \sum_a \pi(a \mid h)\, r(s, a)$, where $\alpha_t(h, s)$ is the weight
of the history $h$ with $t$ steps ending in the state $s$.**

Source: derived here. -/
theorem finiteHorizonValue_eq_sum {M : POMDP S A O ℝ} (hM : M.Stochastic) (b : S → ℝ)
    (π : ObsPolicy A O) (H : ℕ) :
    M.finiteHorizonValue b π H = ∑ t ∈ range H, ∑ h, ∑ s,
      M.historyWeight b π t h s * ∑ a, (π.actionLaw t h a).toReal * M.reward s a := by
  induction H with
  | zero => simp [finiteHorizonValue]
  | succ H ih =>
    rw [sum_range_succ, ← ih, ← sum_weight_reward hM b π H]
    simp only [finiteHorizonValue, Fin.sum_univ_castSucc, mul_add, sum_add_distrib]
    congr 1
    change ∑ q : Trajectory S A O H × (A × S × O), M.weight b π (H + 1) q *
      ∑ j : Fin H, M.reward (Trajectory.stateAt (H + 1) q j.castSucc)
        (Trajectory.actionAt (H + 1) q j.castSucc) = _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun τ _ => ?_
    have hstate : ∀ (q : A × S × O) (j : Fin H),
        Trajectory.stateAt (H + 1) (τ, q) j.castSucc = Trajectory.stateAt H τ j := fun q j => by
      simp [Trajectory.stateAt, j.isLt]
    have haction : ∀ (q : A × S × O) (j : Fin H),
        Trajectory.actionAt (H + 1) (τ, q) j.castSucc = Trajectory.actionAt H τ j := fun q j => by
      simp [Trajectory.actionAt, j.isLt]
    simp only [hstate, haction]
    rw [← sum_mul, sum_weight_succ hM b π H τ]

omit [Fintype A] [Fintype O] [Nonempty A] in
/-- **For a POMDP with finitely many states, every policy and every real vector $b$ on the states,
the weight of a history extended by the action $a$ and the observation $o$ is the probability of $a$
after the history times the unnormalized next belief of the weight of the history.**

Source: derived here. -/
theorem historyWeight_succ (M : POMDP S A O ℝ) (b : S → ℝ) (π : ObsPolicy A O) (t : ℕ)
    (h : ObsHistory A O t) (a : A) (o : O) :
    M.historyWeight b π (t + 1) (h, a, o) =
      (π.actionLaw t h a).toReal •
        NoisierObservations.beliefStep M (M.historyWeight b π t h) a o := by
  funext y
  change ∑ s, M.historyWeight b π t h s * (π.actionLaw t h a).toReal * M.prob s a y *
    M.obs a y o = _
  simp only [Pi.smul_apply, smul_eq_mul, NoisierObservations.beliefStep, mul_sum]
  exact sum_congr rfl fun s _ => by ring

-- One stage of the potential: the expected reward of stage `t` plus the next potential is the
-- average, under the action law, of the action values on the unnormalized beliefs.
private theorem stage_eq (M : POMDP S A O ℝ) (b : S → ℝ) (π : ObsPolicy A O) (t k : ℕ) :
    (∑ h, ∑ s, M.historyWeight b π t h s * ∑ a, (π.actionLaw t h a).toReal * M.reward s a) +
        ∑ h : ObsHistory A O (t + 1),
          NoisierObservations.value M 1 k (M.historyWeight b π (t + 1) h) =
      ∑ h, ∑ a, (π.actionLaw t h a).toReal * M.beliefQ k (M.historyWeight b π t h) a := by
  change _ + ∑ q : ObsHistory A O t × (A × O), _ = _
  simp only [Fintype.sum_prod_type, historyWeight_succ,
    NoisierObservations.value_smul M 1 k ENNReal.toReal_nonneg]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  simp only [beliefQ, one_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun s _ => by ring

-- The potential after `N` stages: the expected rewards so far plus the expected values of the
-- stages left on the unnormalized beliefs are at most the value of all stages.
private theorem sum_add_potential_le (M : POMDP S A O ℝ) (b : S → ℝ) (π : ObsPolicy A O) (H : ℕ) :
    ∀ N ≤ H, ∑ t ∈ range N, (∑ h, ∑ s, M.historyWeight b π t h s *
        ∑ a, (π.actionLaw t h a).toReal * M.reward s a) +
      ∑ h, NoisierObservations.value M 1 (H - N) (M.historyWeight b π N h) ≤
        NoisierObservations.value M 1 H b := by
  intro N
  induction N with
  | zero =>
    intro _
    change 0 + ∑ _h : PUnit, NoisierObservations.value M 1 (H - 0) b ≤ _
    simp
  | succ N ih =>
    intro hN
    obtain ⟨k, hk⟩ : ∃ k, H - N = k + 1 := ⟨H - N - 1, by omega⟩
    have hk' : H - (N + 1) = k := by omega
    rw [sum_range_succ, add_assoc, hk', stage_eq M b π N k]
    refine le_trans ?_ (ih (by omega))
    rw [hk]
    refine add_le_add le_rfl (sum_le_sum fun h _ => ?_)
    rw [value_succ_eq_sup']
    calc ∑ a, (π.actionLaw N h a).toReal * M.beliefQ k (M.historyWeight b π N h) a
        ≤ ∑ a, (π.actionLaw N h a).toReal *
            univ.sup' univ_nonempty (M.beliefQ k (M.historyWeight b π N h)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ a))
            ENNReal.toReal_nonneg
      _ = _ := by rw [← sum_mul, FiniteProbability.sum_toReal_eq_one, one_mul]

/-- **For a stochastic POMDP with finitely many states and observations and a nonempty finite set of
actions, every policy has $H$-step value from every nonnegative initial vector $b_0$ on the states,
a belief included, at most the $H$-step value $V_H(b_0)$ of the belief MDP.**

Source: in substance, L. P. Kaelbling, M. L. Littman and A. R. Cassandra, Planning and acting in
partially observable stochastic domains, Artificial Intelligence 101 (1998) 99–134, Section 3.4. -/
theorem finiteHorizonValue_le_beliefValue {M : POMDP S A O ℝ} (hM : M.Stochastic) {b₀ : S → ℝ}
    (hb₀ : ∀ s, 0 ≤ b₀ s) (π : ObsPolicy A O) (H : ℕ) :
    M.finiteHorizonValue b₀ π H ≤ M.beliefValue H b₀ := by
  have h := sum_add_potential_le M b₀ π H H le_rfl
  rw [Nat.sub_self] at h
  simp only [NoisierObservations.value, sum_const_zero, add_zero] at h
  rw [finiteHorizonValue_eq_sum hM, beliefValue_eq_value hM H b₀ hb₀]
  exact h

/-! ### The greedy policy on beliefs -/

/-- **For a POMDP with finitely many states and a real vector $b_0$ on the states, the unnormalized
belief after an action-observation history is $b_0$ for the empty history and, after the action $a$
and the observation $o$, the unnormalized next belief of the unnormalized belief of the shorter
history.**

Source: introduced here as notation. -/
noncomputable def beliefTrace (M : POMDP S A O ℝ) (b₀ : S → ℝ) : (t : ℕ) → ObsHistory A O t → S → ℝ
  | 0, _ => b₀
  | t + 1, h => NoisierObservations.beliefStep M (beliefTrace M b₀ t h.1) h.2.1 h.2.2

/-- **For a POMDP with finitely many states and observations and a nonempty finite set of actions,
the greedy action of $k$ steps to go at a real vector $b$ is an action maximizing the
unnormalized action values of $k$ steps to go at $b$.**

Source: introduced here as notation. -/
noncomputable def greedyAction (M : POMDP S A O ℝ) (k : ℕ) (b : S → ℝ) : A :=
  (univ.exists_max_image (M.beliefQ k b) univ_nonempty).choose

/-- **For a POMDP with finitely many states and observations and a nonempty finite set of actions, a
horizon $H$ and an initial vector $b_0$, the greedy belief policy plays at a history of $t$ steps
the greedy action of $H - t - 1$ steps to go at the unnormalized belief of the history, with
probability $1$.**

Source: in substance, L. P. Kaelbling, M. L. Littman and A. R. Cassandra, Planning and acting in
partially observable stochastic domains, Artificial Intelligence 101 (1998) 99–134, Section 3.4.
Introduced here as notation. -/
noncomputable def beliefGreedy (M : POMDP S A O ℝ) (H : ℕ) (b₀ : S → ℝ) : ObsPolicy A O :=
  ⟨fun t h => PMF.pure (M.greedyAction (H - t - 1) (M.beliefTrace b₀ t h))⟩

/-- **For a POMDP with finitely many states and observations and a nonempty finite set of actions,
the greedy action of $k$ steps to go at every real vector $b$ attains the maximum of the
unnormalized action values at $b$.**

Source: derived here. -/
theorem beliefQ_greedyAction (M : POMDP S A O ℝ) (k : ℕ) (b : S → ℝ) :
    M.beliefQ k b (M.greedyAction k b) = univ.sup' univ_nonempty (M.beliefQ k b) :=
  le_antisymm (le_sup' _ (mem_univ _)) (sup'_le _ _ fun a _ =>
    (univ.exists_max_image (M.beliefQ k b) univ_nonempty).choose_spec.2 a (mem_univ a))

omit [Fintype A] [Fintype O] [Nonempty A] in
/-- **For a POMDP with finitely many states, every policy and every real vector $b_0$ on the states,
the weight of every history with its final states is a nonnegative multiple of the unnormalized
belief of the history.**

Source: derived here. -/
theorem historyWeight_eq_smul_beliefTrace (M : POMDP S A O ℝ) (b₀ : S → ℝ) (π : ObsPolicy A O) :
    ∀ (t : ℕ) (h : ObsHistory A O t), ∃ c : ℝ, 0 ≤ c ∧
      M.historyWeight b₀ π t h = c • M.beliefTrace b₀ t h
  | 0, _ => ⟨1, zero_le_one, (one_smul ℝ _).symm⟩
  | t + 1, h => by
    obtain ⟨c, hc, hw⟩ := historyWeight_eq_smul_beliefTrace M b₀ π t h.1
    refine ⟨(π.actionLaw t h.1 h.2.1).toReal * c, mul_nonneg ENNReal.toReal_nonneg hc, ?_⟩
    change M.historyWeight b₀ π (t + 1) (h.1, h.2.1, h.2.2) = _
    rw [historyWeight_succ, hw, NoisierObservations.beliefStep_smul, smul_smul]
    rfl

/-- **For a stochastic POMDP with finitely many states and observations and a nonempty finite set of
actions, the greedy belief policy has $H$-step value from every nonnegative initial vector $b_0$ on
the states, a belief included, equal to the $H$-step value $V_H(b_0)$ of the belief MDP.**

Source: in substance, L. P. Kaelbling, M. L. Littman and A. R. Cassandra, Planning and acting in
partially observable stochastic domains, Artificial Intelligence 101 (1998) 99–134, Section 3.4. -/
theorem finiteHorizonValue_beliefGreedy {M : POMDP S A O ℝ} (hM : M.Stochastic) {b₀ : S → ℝ}
    (hb₀ : ∀ s, 0 ≤ b₀ s) (H : ℕ) :
    M.finiteHorizonValue b₀ (M.beliefGreedy H b₀) H = M.beliefValue H b₀ := by
  set π := M.beliefGreedy H b₀
  -- the stages of the greedy policy hold with equality
  have key : ∀ N ≤ H, ∑ t ∈ range N, (∑ h, ∑ s, M.historyWeight b₀ π t h s *
        ∑ a, (π.actionLaw t h a).toReal * M.reward s a) +
      ∑ h, NoisierObservations.value M 1 (H - N) (M.historyWeight b₀ π N h) =
        NoisierObservations.value M 1 H b₀ := by
    intro N
    induction N with
    | zero =>
      intro _
      change 0 + ∑ _h : PUnit, NoisierObservations.value M 1 (H - 0) b₀ = _
      simp
    | succ N ih =>
      intro hN
      obtain ⟨k, hk⟩ : ∃ k, H - N = k + 1 := ⟨H - N - 1, by omega⟩
      have hk' : H - (N + 1) = k := by omega
      rw [sum_range_succ, add_assoc, hk', stage_eq M b₀ π N k, ← ih (by omega), hk]
      refine congrArg _ (sum_congr rfl fun h _ => ?_)
      rw [value_succ_eq_sup']
      obtain ⟨c, hc, hw⟩ := historyWeight_eq_smul_beliefTrace M b₀ π N h
      have hg : M.greedyAction (H - N - 1) (M.beliefTrace b₀ N h) =
          M.greedyAction k (M.beliefTrace b₀ N h) := by rw [show H - N - 1 = k by omega]
      change ∑ a, (PMF.pure (M.greedyAction (H - N - 1) (M.beliefTrace b₀ N h)) a).toReal *
        M.beliefQ k (M.historyWeight b₀ π N h) a = _
      rw [hg, sum_eq_single (M.greedyAction k (M.beliefTrace b₀ N h))
        (fun a _ ha => by rw [PMF.pure_apply, ite_eq_right ha, ENNReal.toReal_zero, zero_mul])
        (fun h => (h (mem_univ _)).elim), PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one,
        one_mul, hw, beliefQ_smul M k hc, beliefQ_greedyAction, mul₀_sup' hc]
      exact sup'_congr _ rfl fun a _ => (beliefQ_smul M k hc _ a).symm
  have h := key H le_rfl
  rw [Nat.sub_self] at h
  simp only [NoisierObservations.value, sum_const_zero, add_zero] at h
  rw [finiteHorizonValue_eq_sum hM, beliefValue_eq_value hM H b₀ hb₀]
  exact h

omit [Fintype A] [Nonempty A] in
/-- **For a stochastic POMDP with finitely many states and observations and a nonnegative initial
vector $b_0$, the unnormalized belief after every action-observation history is nonnegative.**

Source: derived here. -/
theorem beliefTrace_nonneg {M : POMDP S A O ℝ} (hM : M.Stochastic) {b₀ : S → ℝ}
    (hb₀ : ∀ s, 0 ≤ b₀ s) : ∀ (t : ℕ) (h : ObsHistory A O t) (s : S), 0 ≤ M.beliefTrace b₀ t h s
  | 0, _, s => hb₀ s
  | t + 1, h, s => beliefStep_nonneg hM (beliefTrace_nonneg hM hb₀ t h.1) h.2.1 h.2.2 s

omit [Fintype A] [Nonempty A] in
/-- **For a stochastic POMDP with finitely many states and observations and a belief $b_0$, let
the current belief after an action-observation history be its unnormalized belief divided by the
total mass of that belief. The current belief after the empty history is $b_0$. For a history
$(h, a, o)$ whose unnormalized belief has positive mass, the unnormalized belief of $h$ has
positive mass, the observation $o$ after the action $a$ has positive predictive probability at the
current belief $b$ after $h$, and the current belief after $(h, a, o)$ is the update
$\tau(b, a, o)$.** So along a history of positive mass the current belief is $b_0$ updated at each
step.

Source: derived here. -/
theorem smul_beliefTrace_eq_beliefUpdate {M : POMDP S A O ℝ} (hM : M.Stochastic) {b₀ : S → ℝ}
    (hb₀ : ∀ s, 0 ≤ b₀ s) (hb₁ : ∑ s, b₀ s = 1) :
    (∀ h : ObsHistory A O 0, (∑ s, M.beliefTrace b₀ 0 h s)⁻¹ • M.beliefTrace b₀ 0 h = b₀) ∧
    ∀ (t : ℕ) (h : ObsHistory A O t) (a : A) (o : O),
      0 < ∑ s, M.beliefTrace b₀ (t + 1) (h, a, o) s →
      0 < ∑ s, M.beliefTrace b₀ t h s ∧
      ∃ h₂ : 0 < M.predictiveProb ((∑ s, M.beliefTrace b₀ t h s)⁻¹ • M.beliefTrace b₀ t h) a o,
        (∑ s, M.beliefTrace b₀ (t + 1) (h, a, o) s)⁻¹ • M.beliefTrace b₀ (t + 1) (h, a, o) =
          M.beliefUpdate ((∑ s, M.beliefTrace b₀ t h s)⁻¹ • M.beliefTrace b₀ t h) a o h₂ := by
  refine ⟨fun h => ?_, fun t h a o hpos => ?_⟩
  · change (∑ s, b₀ s)⁻¹ • b₀ = b₀
    rw [hb₁, inv_one, one_smul]
  · have hxn : ∀ s, 0 ≤ M.beliefTrace b₀ t h s := beliefTrace_nonneg hM hb₀ t h
    change 0 < ∑ s, NoisierObservations.beliefStep M (M.beliefTrace b₀ t h) a o s at hpos
    change _ ∧ ∃ _ : _, (∑ s, NoisierObservations.beliefStep M (M.beliefTrace b₀ t h) a o s)⁻¹ •
      NoisierObservations.beliefStep M (M.beliefTrace b₀ t h) a o = _
    rw [sum_beliefStep] at hpos ⊢
    set x := M.beliefTrace b₀ t h with hx
    have hm : 0 < ∑ s, x s := by
      refine lt_of_le_of_ne (sum_nonneg fun s _ => hxn s) fun hm => ?_
      have hx0 : x = (0 : ℝ) • x := by
        funext s
        simp [(sum_eq_zero_iff_of_nonneg fun s _ => hxn s).1 hm.symm s (mem_univ s)]
      rw [hx0, ← sum_beliefStep, NoisierObservations.beliefStep_smul] at hpos
      simp at hpos
    have hpp : M.predictiveProb ((∑ s, x s)⁻¹ • x) a o =
        (∑ s, x s)⁻¹ * M.predictiveProb x a o := by
      rw [← sum_beliefStep, ← sum_beliefStep, NoisierObservations.beliefStep_smul]
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    have h₂ : 0 < M.predictiveProb ((∑ s, x s)⁻¹ • x) a o := by
      rw [hpp]
      exact mul_pos (inv_pos.2 hm) hpos
    refine ⟨hm, h₂, funext fun y => ?_⟩
    have hy := congrFun (beliefStep_eq_smul M ((∑ s, x s)⁻¹ • x) a o h₂) y
    rw [NoisierObservations.beliefStep_smul, hpp] at hy
    simp only [Pi.smul_apply, smul_eq_mul] at hy ⊢
    rw [mul_assoc] at hy
    rw [mul_left_cancel₀ (inv_ne_zero hm.ne') hy, ← mul_assoc, inv_mul_cancel₀ hpos.ne',
      one_mul]

/-- **For a stochastic POMDP with finitely many states and observations and a nonempty finite set of
actions, a nonnegative initial vector $b_0$, $k$ steps to go and a history $h$ whose
unnormalized belief has positive mass, the greedy action at $h$ maximizes
$\rho(b, a) + \sum_{o : \Pr(o \mid b, a) > 0} \Pr(o \mid b, a)\, V_k(\tau(b, a, o))$ over the
actions $a$, where $b$ is the current belief, the normalized unnormalized belief of $h$.**

Source: derived here. -/
theorem greedyAction_beliefTrace_le {M : POMDP S A O ℝ} (hM : M.Stochastic) {b₀ : S → ℝ}
    (hb₀ : ∀ s, 0 ≤ b₀ s) (k t : ℕ) (h : ObsHistory A O t)
    (hpos : 0 < ∑ s, M.beliefTrace b₀ t h s) (a : A) :
    let b := (∑ s, M.beliefTrace b₀ t h s)⁻¹ • M.beliefTrace b₀ t h
    let g := M.greedyAction k (M.beliefTrace b₀ t h)
    (∑ s, b s * M.reward s a + ∑ o, if h : 0 < M.predictiveProb b a o then
        M.predictiveProb b a o * M.beliefValue k (M.beliefUpdate b a o h) else 0) ≤
      ∑ s, b s * M.reward s g + ∑ o, if h : 0 < M.predictiveProb b g o then
        M.predictiveProb b g o * M.beliefValue k (M.beliefUpdate b g o h) else 0 := by
  intro b g
  have hc : 0 ≤ (∑ s, M.beliefTrace b₀ t h s)⁻¹ := (inv_pos.2 hpos).le
  have hb : ∀ s, 0 ≤ b s := fun s =>
    mul_nonneg hc (beliefTrace_nonneg hM hb₀ t h s)
  rw [← beliefQ_eq hM k hb, ← beliefQ_eq hM k hb, beliefQ_smul M k hc, beliefQ_smul M k hc,
    beliefQ_greedyAction]
  exact mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ a)) hc

/-- **For a stochastic POMDP with finitely many states and observations and a nonempty finite set of
actions, for every nonnegative initial vector $b_0$ on the states, a belief included, the greatest
$H$-step value of a history-dependent randomized policy is the $H$-step value $V_H(b_0)$ of the
belief MDP, attained by the greedy belief policy.**

Source: in substance, L. P. Kaelbling, M. L. Littman and A. R. Cassandra, Planning and acting in
partially observable stochastic domains, Artificial Intelligence 101 (1998) 99–134, Section 3.4. -/
theorem isGreatest_finiteHorizonValue {M : POMDP S A O ℝ} (hM : M.Stochastic) {b₀ : S → ℝ}
    (hb₀ : ∀ s, 0 ≤ b₀ s) (H : ℕ) :
    IsGreatest (Set.range fun π : ObsPolicy A O => M.finiteHorizonValue b₀ π H)
      (M.beliefValue H b₀) :=
  ⟨⟨_, finiteHorizonValue_beliefGreedy hM hb₀ H⟩,
    by rintro _ ⟨π, rfl⟩; exact finiteHorizonValue_le_beliefValue hM hb₀ π H⟩

/-- **For a stochastic POMDP with finitely many states and observations and a nonempty finite set of
actions, for every nonnegative initial vector $b_0$ on the states, a belief included, the supremum
of the $H$-step value over all history-dependent randomized policies is the $H$-step value
$V_H(b_0)$ of the belief MDP.**

Source: in substance, L. P. Kaelbling, M. L. Littman and A. R. Cassandra, Planning and acting in
partially observable stochastic domains, Artificial Intelligence 101 (1998) 99–134, Section 3.4. -/
theorem iSup_finiteHorizonValue {M : POMDP S A O ℝ} (hM : M.Stochastic) {b₀ : S → ℝ}
    (hb₀ : ∀ s, 0 ≤ b₀ s) (H : ℕ) :
    ⨆ π : ObsPolicy A O, M.finiteHorizonValue b₀ π H = M.beliefValue H b₀ :=
  (isGreatest_finiteHorizonValue hM hb₀ H).csSup_eq

end POMDP

end Cslib.Algorithms.Lean.MarkovDecision
