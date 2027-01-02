/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman

/-!
# The advantage-learning operator and action gaps

For a finite Markov decision process with stochastic transitions, discount $0 \le \gamma < 1$ and
$\alpha < 1$, the advantage-learning operator acts on action values $Q$ by

$$(T_{AL} Q)(s, a) = (T Q)(s, a) - \alpha \bigl(\max_b Q(s, b) - Q(s, a)\bigr),$$

where $T$ is the Bellman optimality operator on action values (`qBellman`). This file proves that
its only fixed point is $\tilde Q = Q^* - \frac{\alpha}{1 - \alpha}(V^* - Q^*)$, where $Q^*$ and
$V^*$ are the optimal action values and values. So the state maxima of $\tilde Q$ are the optimal
values, the optimal actions are those of $Q^*$, and every action gap $V^*(s) - Q^*(s, a)$ is
multiplied by $1 / (1 - \alpha)$, which is at least $1$ when $\alpha \ge 0$
(`advantageLearning_spec`).

## Implementation notes

The operator need not be a contraction in the sup metric: with one state, two actions, $\gamma = 0$
and $\alpha = 3/4$ it moves two action-value functions at distance $1$ to distance $3/2$ (see the
tests). Uniqueness of the fixed point is proved directly. If $T_{AL} Q = Q$, then
$(TQ)(s, a) = (1 - \alpha) Q(s, a) + \alpha \max_b Q(s, b)$, which is at most $\max_b Q(s, b)$ with
equality at a maximizing action; so $\max_b Q(\cdot, b)$ is a fixed point of the Bellman optimality
operator, hence equals $V^*$, and then $TQ = Q^*$ determines $Q$.

## References

* M. G. Bellemare, G. Ostrovski, A. Guez, P. S. Thomas and R. Munos, *Increasing the Action Gap:
  New Operators for Reinforcement Learning*, AAAI 2016 (not read; unverified), as background on
  the advantage-learning operator.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Advantage-learning operator.** Let $M$ be a Markov decision process with finitely many
states $S$, a nonempty finite set of actions $A$, real rewards $r(s, a)$ and real transition values
$P(s, a, s')$, and let $\gamma$ and $\alpha$ be real numbers. The advantage-learning operator sends
an action-value function $Q$ to
$(T_{AL} Q)(s, a) = (TQ)(s, a) - \alpha \bigl(\max_b Q(s, b) - Q(s, a)\bigr)$, where
$(TQ)(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') \max_b Q(s', b)$ is the Bellman optimality
operator on action values.

Source: introduced here. Background: M. G. Bellemare, G. Ostrovski, A. Guez, P. S. Thomas and
R. Munos, *Increasing the Action Gap: New Operators for Reinforcement Learning*, AAAI 2016
(not read; unverified). -/
noncomputable def advantageLearning (M : MDP S A ℝ) (γ α : ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  fun p => qBellman M γ Q p - α * (qMax Q p.1 - Q p)

omit [Fintype S] in
-- Every action value is at most the state maximum.
private theorem le_qMax (Q : S × A → ℝ) (s : S) (a : A) : Q (s, a) ≤ qMax Q s :=
  Finset.le_sup' (fun b => Q (s, b)) (Finset.mem_univ a)

omit [Fintype S] in
-- The state maximum is attained.
private theorem exists_eq_qMax (Q : S × A → ℝ) (s : S) : ∃ a, Q (s, a) = qMax Q s := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b => Q (s, b))
  exact ⟨a, ha.symm⟩

/-- **The advantage-learning operator increases action gaps.** Let $M$ be a Markov decision
process with finitely many states $S$, a nonempty finite set of actions $A$, real rewards
$r(s, a)$ and transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$,
and let $0 \le \gamma < 1$ and $\alpha < 1$. Let $Q^*$ be the optimal action values, the
fixed point of the Bellman optimality operator on action values, and $V^*$ the optimal values, the
fixed point of the Bellman optimality operator, so that $\max_a Q^*(s, a) = V^*(s)$. Let $T_{AL}$
be the advantage-learning operator,
$(T_{AL} Q)(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') \max_b Q(s', b) -
\alpha \bigl(\max_b Q(s, b) - Q(s, a)\bigr)$, and let
$\tilde Q(s, a) = Q^*(s, a) - \frac{\alpha}{1 - \alpha} \bigl(V^*(s) - Q^*(s, a)\bigr)$. Then:

1. an action-value function $Q$ is a fixed point of $T_{AL}$ if and only if $Q = \tilde Q$;
2. $\max_a \tilde Q(s, a) = V^*(s)$ for every state $s$;
3. the optimal actions are the same: $\tilde Q(s, a) = V^*(s)$ if and only if $Q^*(s, a) = V^*(s)$;
4. every action gap is multiplied by $1 / (1 - \alpha)$:
   $V^*(s) - \tilde Q(s, a) = \bigl(V^*(s) - Q^*(s, a)\bigr) / (1 - \alpha)$;
5. if moreover $\alpha \ge 0$, every action gap increases:
   $V^*(s) - Q^*(s, a) \le V^*(s) - \tilde Q(s, a)$.

Source: derived here. Background: M. G. Bellemare, G. Ostrovski, A. Guez, P. S. Thomas and
R. Munos, *Increasing the Action Gap: New Operators for Reinforcement Learning*, AAAI 2016
(not read; unverified). -/
theorem advantageLearning_spec {M : MDP S A ℝ} {γ α : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hα1 : α < 1) :
    (∀ Q, advantageLearning M γ α Q = Q ↔
      Q = fun p => optimalQ M γ hM hγ0 hγ1 p -
        α / (1 - α) * (optimalValue M γ hM hγ0 hγ1 p.1 - optimalQ M γ hM hγ0 hγ1 p)) ∧
    (qMax fun p => optimalQ M γ hM hγ0 hγ1 p -
        α / (1 - α) * (optimalValue M γ hM hγ0 hγ1 p.1 - optimalQ M γ hM hγ0 hγ1 p)) =
      optimalValue M γ hM hγ0 hγ1 ∧
    (∀ s a, optimalQ M γ hM hγ0 hγ1 (s, a) -
          α / (1 - α) * (optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a)) =
        optimalValue M γ hM hγ0 hγ1 s ↔
      optimalQ M γ hM hγ0 hγ1 (s, a) = optimalValue M γ hM hγ0 hγ1 s) ∧
    (∀ s a, optimalValue M γ hM hγ0 hγ1 s - (optimalQ M γ hM hγ0 hγ1 (s, a) -
          α / (1 - α) * (optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a))) =
        (optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a)) / (1 - α)) ∧
    (0 ≤ α → ∀ s a, optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a) ≤
      optimalValue M γ hM hγ0 hγ1 s - (optimalQ M γ hM hγ0 hγ1 (s, a) -
        α / (1 - α) * (optimalValue M γ hM hγ0 hγ1 s - optimalQ M γ hM hγ0 hγ1 (s, a)))) := by
  set Qs := optimalQ M γ hM hγ0 hγ1
  set Vs := optimalValue M γ hM hγ0 hγ1
  set Qt : S × A → ℝ := fun p => Qs p - α / (1 - α) * (Vs p.1 - Qs p)
  have h1α : 0 < 1 - α := by linarith
  have hmaxQ : qMax Qs = Vs := qMax_optimalQ hM hγ0 hγ1
  have hQV : ∀ s a, Qs (s, a) ≤ Vs s := fun s a => hmaxQ ▸ le_qMax Qs s a
  -- if at each state `s` every value `R (s, b)` is at most `V s` and one equals it, `qMax R = V`
  have hmax {R : S × A → ℝ} {V : S → ℝ} (hle : ∀ s b, R (s, b) ≤ V s)
      (heq : ∀ s, ∃ a, R (s, a) = V s) : qMax R = V := by
    funext s
    obtain ⟨a, ha⟩ := heq s
    exact le_antisymm (Finset.sup'_le _ _ fun b _ => hle s b) (ha ▸ le_qMax R s a)
  -- item 4: the gap formula
  have hgap : ∀ s a, Vs s - Qt (s, a) = (Vs s - Qs (s, a)) / (1 - α) := fun s a => by
    simp only [Qt]
    field_simp
    ring
  -- item 3: the optimal actions
  have hopt : ∀ s a, Qt (s, a) = Vs s ↔ Qs (s, a) = Vs s := fun s a => by
    rw [eq_comm, ← sub_eq_zero, hgap, div_eq_zero_iff, or_iff_left h1α.ne', sub_eq_zero, eq_comm]
  -- item 2: the state maxima
  have hmaxQt : qMax Qt = Vs := hmax
    (fun s b => sub_nonneg.1 (hgap s b ▸ div_nonneg (sub_nonneg.2 (hQV s b)) h1α.le)) fun s =>
      (exists_eq_qMax Qs s).imp fun a ha => (hopt s a).2 (ha.trans (congrFun hmaxQ s))
  -- the Bellman image of an action-value function whose state maxima are `V*`
  have hTV : ∀ Q : S × A → ℝ, qMax Q = Vs → qBellman M γ Q = Qs := fun Q hQ => by
    funext ⟨s, a⟩
    change qValue M γ (qMax Q) s a = Qs (s, a)
    rw [hQ]
    exact (optimalQ_eq_qValue hM hγ0 hγ1 s a).symm
  refine ⟨fun Q => ⟨fun hQ => ?_, ?_⟩, hmaxQt, hopt, hgap, fun hα0 s a => ?_⟩
  · -- item 1: uniqueness, with no contraction argument
    have hpt : ∀ s a, qBellman M γ Q (s, a) = (1 - α) * Q (s, a) + α * qMax Q s := fun s a => by
      have h := congrFun hQ (s, a)
      simp only [advantageLearning] at h
      linarith
    have hmaxT : qMax (qBellman M γ Q) = qMax Q := hmax
      (fun s b => by rw [hpt]; nlinarith [le_qMax Q s b]) fun s =>
        (exists_eq_qMax Q s).imp fun a ha => by rw [hpt, ha]; ring
    have hV : qMax Q = Vs :=
      eq_optimalValue_of_bellman_eq hM hγ0 hγ1 ((qMax_qBellman M γ Q).symm.trans hmaxT)
    funext ⟨s, a⟩
    have h1 := hpt s a
    rw [hTV Q hV, hV] at h1
    simp only [Qt]
    field_simp
    linarith
  · -- item 1: existence
    rintro rfl
    funext ⟨s, a⟩
    simp only [advantageLearning, hTV Qt hmaxQt, hmaxQt]
    rw [hgap s a]
    simp only [Qt]
    ring
  · -- item 5: the gaps increase when `α ≥ 0`
    change Vs s - Qs (s, a) ≤ Vs s - Qt (s, a)
    rw [hgap s a, le_div_iff₀ h1α]
    nlinarith [hQV s a]

end Cslib.Algorithms.Lean.MarkovDecision
