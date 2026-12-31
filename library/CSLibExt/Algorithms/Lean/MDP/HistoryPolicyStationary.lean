/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stationary deterministic policies as history-dependent policies

A history-dependent randomized policy (`HistoryPolicy`) chooses an action law after every finite
history, and its trajectory laws `HistoryPolicy.law` are probability mass functions on finite
histories. This module records how these laws marginalize from one time to the previous one,
embeds deterministic stationary policies `σ : S → A` into the history-dependent class, and shows
that the discounted value of the embedded policy, defined from the trajectory laws, is the
Bellman fixed point `policyValue` of `σ`.

## Main definitions

* `HistoryPolicy.ofStationary σ`: the policy that plays `σ` at the current state after every
  history, with every action available.
* `HistoryPolicy.ofMarkov σ`: the policy that plays `σ t` at the current state after every
  history of length `t`, with every action available; for a constant `σ` it is
  `HistoryPolicy.ofStationary` (`HistoryPolicy.ofMarkov_const`).

## Main results

* `HistoryPolicy.sum_law_succ_mul`: integrating a function of a history of `t + 1` transitions
  against the trajectory law first over the last next state, then over the last action, and then
  over the history of `t` transitions.
* `HistoryPolicy.sum_law_zero_mul` and `HistoryPolicy.sum_ofMarkov_actionLaw_mul`: the law of
  the histories with no transition is the point mass at the initial state, and the action law of
  a Markov policy is a point mass.
* `HistoryPolicy.sum_law_succ_toReal` and `HistoryPolicy.map_fst_law_succ`: the trajectory laws
  marginalize consistently: forgetting the last action and next state of a history of `t + 1`
  transitions gives the law of the history of `t` transitions.
* `HistoryPolicy.discountedValue_ofStationary`: for `0 ≤ γ < 1`, the discounted value of the
  embedded policy from every initial state is the value `policyValue` of `σ`.

The absolute convergence of the value series, for every history-dependent policy, is
`HistoryPolicy.summable_abs_discountedReward`.

## References

* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory
  and Algorithms*, June 27, 2026 draft, §1.1.1 (histories, history-dependent and stationary
  deterministic policies, values as expected discounted sums), Lemma 1.4 (Bellman consistency
  for stationary policies), Corollary 1.5 (uniqueness of the fixed point) and Theorem 1.7 (the
  class of all, possibly non-stationary and randomized, policies).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

namespace HistoryPolicy

variable {S A : Type u}

/-- The history-dependent policy that plays the deterministic stationary policy `σ`: after every
history it chooses `σ` of the current state with probability one. Every action is available. -/
noncomputable def ofStationary (σ : S → A) : HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t h := PMF.pure (σ (History.last t h))
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

@[simp]
theorem ofStationary_actionLaw (σ : S → A) (t : ℕ) (h : History S A t) :
    (ofStationary σ).actionLaw t h = PMF.pure (σ (History.last t h)) :=
  rfl

/-- **The history-dependent policy of a deterministic Markov policy $\sigma$, with every action
available in every state, puts mass $1$ on the action $\sigma_t(s_t)$ after any history of length
$t$ ending in the state $s_t$.**

Source: introduced here as notation. -/
noncomputable def ofMarkov (σ : ℕ → S → A) : HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t h := PMF.pure (σ t (History.last t h))
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

/-- **For a deterministic stationary policy $\sigma$, the history-dependent policy of the Markov
policy that plays $\sigma$ at every time is the history-dependent policy that plays $\sigma$.**

Source: derived here. -/
theorem ofMarkov_const (σ : S → A) : ofMarkov (fun _ => σ) = ofStationary σ :=
  rfl

/-- **For a deterministic Markov policy $\sigma$ with finitely many actions, a time $t$, a history
$x$ of length $t$ ending in the state $s_t$ and a real function $G$ of the actions, the sum of $G$
weighted by the action law of the history-dependent policy of $\sigma$ after $x$ is
$G(\sigma_t(s_t))$.**

Source: derived here. -/
theorem sum_ofMarkov_actionLaw_mul [Fintype A] (σ : ℕ → S → A) (t : ℕ) (x : History S A t)
    (G : A → ℝ) :
    ∑ a, ((ofMarkov σ).actionLaw t x a).toReal * G a = G (σ t (History.last t x)) := by
  classical
  change ∑ a, (PMF.pure (σ t (History.last t x)) a).toReal * G a = _
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

variable [Fintype S] [Fintype A] [DecidableEq S]
variable {available : S → Set A} (M : MDP S A ℝ) (hM : M.Stochastic)
  (π : HistoryPolicy available) (s₀ : S)

/-- For a stochastic MDP `M` with finitely many states and actions and decidable state equality,
a policy `π : HistoryPolicy available`, an initial state `s₀`, a history `x` of `t` transitions,
and a function `F : A → S → ℝ`, the sum of `F` weighted by the trajectory masses of extensions of
`x` equals the mass of `x` times the nested sum of `F` weighted first by the transition
probabilities and then by the action law at `x`. -/
private theorem sum_law_succ_extend_mul (t : ℕ) (x : History S A t) (F : A → S → ℝ) :
    ∑ q : A × S, (law M hM π s₀ (t + 1) (x, q)).toReal * F q.1 q.2 =
      (law M hM π s₀ t x).toReal *
        ∑ a, (π.actionLaw t x a).toReal * ∑ s, M.prob (History.last t x) a s * F a s := by
  simp only [Fintype.sum_prod_type, law_toReal_apply_succ M hM π s₀ t x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring

/-- For a stochastic MDP with finitely many states and actions, integrating a function of a
history of `t + 1` transitions against the trajectory law: first over the last next state, then
over the last action, then over the history of `t` transitions. -/
theorem sum_law_succ_mul (t : ℕ) (F : History S A t → A → S → ℝ) :
    ∑ p : History S A t × (A × S), (law M hM π s₀ (t + 1) p).toReal * F p.1 p.2.1 p.2.2 =
      ∑ x : History S A t, (law M hM π s₀ t x).toReal *
        ∑ a, (π.actionLaw t x a).toReal * ∑ s, M.prob (History.last t x) a s * F x a s := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => sum_law_succ_extend_mul M hM π s₀ t x (F x)

/-- **For a stochastic Markov decision process with finitely many states and actions, a
history-dependent randomized policy, an initial state $s_0$ and a real function $f$ of the states,
the expectation of $f$ at the last state of a history with no transition, under the trajectory law
from $s_0$, is $f(s_0)$.**

Source: derived here. -/
theorem sum_law_zero_mul (f : S → ℝ) :
    ∑ x : History S A 0, (law M hM π s₀ 0 x).toReal * f (History.last 0 x) = f s₀ := by
  have h : ∀ x : History S A 0, (law M hM π s₀ 0 x).toReal * f (History.last 0 x) =
      if x = s₀ then f x else 0 := fun x => by
    rw [law_toReal_apply, weight, factors, History.origin, History.last, List.prod_nil, mul_one,
      ite_mul, one_mul, zero_mul]
  simp only [h, Fintype.sum_ite_eq']

/-- **Marginal consistency.** For a stochastic MDP with finitely many states and actions,
summing the trajectory law over the last action and next state of a history of `t + 1`
transitions gives the mass of its prefix. -/
theorem sum_law_succ_toReal (t : ℕ) (h : History S A t) :
    ∑ q : A × S, (law M hM π s₀ (t + 1) (h, q)).toReal = (law M hM π s₀ t h).toReal := by
  have hext := sum_law_succ_extend_mul M hM π s₀ t h (fun _ _ => 1)
  have hact : (∑ a, (π.actionLaw t h a).toReal) = 1 :=
    (isRowStochastic_ofPMF (fun _ : S => π.actionLaw t h)).2 s₀
  simpa only [mul_one, hM.2 (History.last t h), hact] using hext

/-- **Marginal consistency**, as probability mass functions: for a stochastic MDP with finitely
many states and actions, forgetting the last action and next state of a history of `t + 1`
transitions gives the law of the history of `t` transitions. -/
theorem map_fst_law_succ (t : ℕ) :
    (law M hM π s₀ (t + 1)).map Prod.fst = law M hM π s₀ t := by
  classical
  refine PMF.ext fun h => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).mp ?_
  rw [← sum_law_succ_toReal M hM π s₀ t h, ← ENNReal.toReal_sum fun q _ => PMF.apply_ne_top _ _,
    PMF.map_apply]
  change (∑' a : History S A t × (A × S), if h = a.1 then law M hM π s₀ (t + 1) a else 0).toReal = _
  rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_eq_single h fun x hx =>
    Finset.sum_eq_zero fun q _ => ite_eq_right (Ne.symm hx)]
  simp

private noncomputable def histpol2r_mean (σ : S → A) (f : S → ℝ) (s : S) (t : ℕ) : ℝ :=
  ∑ x : History S A t, (law M hM (ofStationary σ) s t x).toReal * f (History.last t x)

private theorem histpol2r_pure_sum {S A : Type u} [Fintype A] (σ : S → A) (t : ℕ)
    (x : History S A t) (G : A → ℝ) :
    ∑ a, ((ofStationary σ).actionLaw t x a).toReal * G a = G (σ (History.last t x)) :=
  sum_ofMarkov_actionLaw_mul (fun _ => σ) t x G

private theorem histpol2r_mean_zero (σ : S → A) (f : S → ℝ) (s : S) :
    histpol2r_mean M hM σ f s 0 = f s :=
  sum_law_zero_mul M hM (ofStationary σ) s f

private theorem histpol2r_mean_succ (σ : S → A) (f : S → ℝ) (s : S) (u : ℕ) :
    histpol2r_mean M hM σ f s (u + 1) = histpol2r_mean M hM σ
      (fun s₁ => ∑ s', M.prob s₁ (σ s₁) s' * f s') s u :=
  (sum_law_succ_mul M hM (ofStationary σ) s u fun _ _ s' => f s').trans
    (Finset.sum_congr rfl fun x _ => congrArg _ (histpol2r_pure_sum σ u x _))

private theorem histpol2r_tower (σ : S → A) (s : S) (t : ℕ) (f : S → ℝ) :
    histpol2r_mean M hM σ f s (t + 1)
      = ∑ s', M.prob s (σ s) s' * histpol2r_mean M hM σ f s' t := by
  induction t generalizing f with
  | zero => simp only [histpol2r_mean_succ, histpol2r_mean_zero]
  | succ t ih =>
    rw [histpol2r_mean_succ, ih]
    simp only [histpol2r_mean_succ]

private theorem histpol2r_expected_eq_mean (σ : S → A) (s : S) (t : ℕ) :
    expectedReward M hM (ofStationary σ) s t
      = histpol2r_mean M hM σ (fun s' => M.reward s' (σ s')) s t := by
  refine (sum_law_succ_mul M hM (ofStationary σ) s t
    fun x a _ => M.reward (History.last t x) a).trans ?_
  refine Finset.sum_congr rfl fun x _ => congrArg _ ((histpol2r_pure_sum σ t x _).trans ?_)
  rw [← Finset.sum_mul, hM.2, one_mul]

/-- **Stationary deterministic policies embed with their values.** For a stochastic MDP with
finitely many states and actions and a discount `0 ≤ γ < 1`, the discounted value of the
history-dependent policy that plays `σ`, the series of discounted expected stage rewards under
its trajectory laws, is the value `policyValue` of `σ`, the fixed point of the Bellman operator
of `σ`, from every initial state. -/
theorem discountedValue_ofStationary {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) :
    discountedValue M hM (ofStationary σ) s₀ γ = policyValue M γ hM hγ0 hγ1 σ s₀ := by
  have hCbound (s : S) (a : A) : |M.reward s a| ≤ ∑ s, ∑ a, |M.reward s a| :=
    (Finset.single_le_sum (fun a _ => abs_nonneg (M.reward s a)) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun a _ => abs_nonneg (M.reward s a))
        (Finset.mem_univ s))
  have hsum (s : S) : Summable fun t : ℕ => γ ^ t * expectedReward M hM (ofStationary σ) s t :=
    .of_abs (summable_abs_discountedReward M hM (ofStationary σ) s hγ0 hγ1 hCbound)
  refine congrFun (eq_policyValue_of_policyBellman_eq (V := fun s =>
    discountedValue M hM (ofStationary σ) s γ) hM hγ0 hγ1 σ (funext fun s => ?_)) s₀
  change M.reward s (σ s) + γ * ∑ s', M.prob s (σ s) s' *
    ∑' t : ℕ, γ ^ t * expectedReward M hM (ofStationary σ) s' t =
      ∑' t : ℕ, γ ^ t * expectedReward M hM (ofStationary σ) s t
  rw [(hsum s).tsum_eq_zero_add, pow_zero, one_mul]
  -- The first expected reward is `M.reward s (σ s)`; each later one averages over the next state.
  simp only [histpol2r_expected_eq_mean, histpol2r_mean_zero, histpol2r_tower] at hsum ⊢
  simp only [← tsum_mul_left, Finset.mul_sum]
  rw [← Summable.tsum_finsetSum fun s' _ => ((hsum s').mul_left _).mul_left _]
  congr 1
  refine tsum_congr fun t => Finset.sum_congr rfl fun s' _ => ?_
  rw [pow_succ']
  ring

end HistoryPolicy
end Cslib.Algorithms.Lean.MarkovDecision
