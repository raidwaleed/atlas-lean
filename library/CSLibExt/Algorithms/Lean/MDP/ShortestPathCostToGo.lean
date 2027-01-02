/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ShortestPathActionSets
public import CSLibExt.Algorithms.Lean.MDP.ShortestPathWeightedContraction
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic

/-!
# Costs to go of a stochastic shortest path problem with a termination state

A stochastic shortest path problem with a cost-free absorbing state $\bar s$ has a finite set of
states $S$ containing $\bar s$, finite sets $U(s)$ of available actions, transition probabilities
$p(s, a, s')$ and mean costs $\bar c(s, a)$. A stationary policy $\pi$ is proper when the chain
with transition probabilities $p(s, \pi(s), \cdot)$ reaches $\bar s$ with probability tending to
$1$; its cost to go is $V^\pi(s) = \limsup_T \mathbb E[\sum_{t=0}^{T} \bar c(s_t, \pi(s_t))]$.
This module relates the problem to the problem of `StochasticShortestPath` on the states
$s \ne \bar s$, with rewards $-\bar c$, through its extension by copies.

* `chainMatrix`, `IsProperPolicy`, `costToGo`, `optimalCostToGo`, `optimalCostQ`, `reducedMDP`.
* `isProperPolicy_iff`: a policy is proper if and only if its restriction is proper there.
* `sum_cost_val`, `costToGo_sbar`, `costToGo_of_isProperPolicy`: the costs to go are minus the
  values there, and $0$ at $\bar s$.

## Proof

Since $\bar s$ is absorbing, the powers of the chain matrix restricted to the states
$s \ne \bar s$ are the powers of the transition matrix there, and the probability of being at
$\bar s$ at time $t$ is one minus the mass left among the other states. A proper policy there
has summable powers, so this mass tends to $0$; conversely, once every row sum is below $1$ the
policy is proper (`proper_of_exists_sum_pow_lt_one`).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Filter Topology Matrix

variable {S A : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
/-- **Transition matrix of a stationary policy on all states. For transition probabilities
$p(s, a, s')$ on a set of states and a stationary policy $\pi$: the matrix
$P_\pi(s, s') = p(s, \pi(s), s')$.**

Source: introduced here, as notation. -/
def chainMatrix (p : S → A → S → ℝ) (π : S → A) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ p s (π s) s'

omit [Fintype S] [DecidableEq S] in
/-- **The matrix of a policy from transition probabilities is the transition matrix. Let $S$ be a
set of states, $M$ a Markov decision process on $S$ with transition
probabilities $P(s, a, s')$ and $\pi$ a stationary policy. Then the matrix
$P_\pi(s, s') = P(s, \pi(s), s')$ built from the transition probabilities of $M$ is the transition
matrix of $\pi$ in $M$.**

Source: derived here. -/
theorem chainMatrix_prob (M : MDP S A ℝ) (π : S → A) :
    chainMatrix M.prob π = transitionMatrix M π :=
  rfl

/-- **Proper policy. For transition probabilities $p(s, a, s')$ on a finite set of states with
decidable equality and a state $\bar s$, a stationary policy $\pi$ is proper when, from every
state $s$, the probability $(P_\pi^t)(s, \bar s)$ that the Markov chain with transition
probabilities $p(s, \pi(s), \cdot)$ started at $s$ is at $\bar s$ at time $t$ tends to $1$ as
$t \to \infty$.**

Source: introduced here, as notation. -/
def IsProperPolicy (p : S → A → S → ℝ) (sbar : S) (π : S → A) : Prop :=
  ∀ s, Tendsto (fun t ↦ (chainMatrix p π ^ t) s sbar) atTop (𝓝 1)

/-- **Cost to go of a stationary policy. For transition probabilities $p(s, a, s')$ on a finite set
of states with decidable equality, mean costs $\bar c(s, a)$ and a stationary policy $\pi$: the
extended real $V^\pi(s) = \limsup_{T \to \infty} \sum_{t=0}^{T} (P_\pi^t \bar c_\pi)(s)$, the limit
superior of the expected costs of the first $T + 1$ steps of the Markov chain with transition
probabilities $p(s, \pi(s), \cdot)$ started at $s$, where $\bar c_\pi(s) = \bar c(s, \pi(s))$.**

Source: introduced here, as notation. -/
noncomputable def costToGo (p : S → A → S → ℝ) (c : S → A → ℝ) (π : S → A) (s : S) : EReal :=
  limsup (fun T : ℕ ↦
    (((∑ t ∈ range (T + 1), chainMatrix p π ^ t *ᵥ fun s' ↦ c s' (π s')) s : ℝ) : EReal)) atTop

/-- **Optimal cost to go. For transition probabilities $p(s, a, s')$ on a finite set of states with
decidable equality, mean costs $\bar c(s, a)$ and sets $U(s)$ of available actions: the extended
real $V^*(s) = \inf_\pi V^\pi(s)$ over the stationary policies $\pi$ with $\pi(s) \in U(s)$ for
every state; it is $+\infty$ when there is no such policy.**

Source: introduced here, as notation. -/
noncomputable def optimalCostToGo (p : S → A → S → ℝ) (c : S → A → ℝ) (U : S → Finset A)
    (s : S) : EReal :=
  ⨅ (π : S → A) (_ : ∀ s, π s ∈ U s), costToGo p c π s

/-- **Optimal action cost. For transition probabilities $p(s, a, s')$ on a finite set of states with
decidable equality, mean costs $\bar c(s, a)$ and sets $U(s)$ of available actions:
$Q^*(s, a) = \bar c(s, a) + \sum_{s'} p(s, a, s') V^*(s')$, where an infinite value of $V^*(s')$ is
read as $0$.**

Source: introduced here, as notation. -/
noncomputable def optimalCostQ (p : S → A → S → ℝ) (c : S → A → ℝ) (U : S → Finset A) (s : S)
    (a : A) : ℝ :=
  c s a + ∑ s', p s a s' * (optimalCostToGo p c U s').toReal

omit [Fintype S] [DecidableEq S] in
/-- **The problem on the nonterminal states. For transition probabilities $p(s, a, s')$, mean
costs $\bar c(s, a)$ and a state $\bar s$: the Markov decision process on the states $s \ne \bar s$
with rewards $-\bar c(s, a)$ and transition probabilities $p(s, a, s')$ among these states.**

Source: introduced here, as notation. -/
def reducedMDP (p : S → A → S → ℝ) (c : S → A → ℝ) (sbar : S) : MDP {s // s ≠ sbar} A ℝ :=
  ⟨fun s a ↦ -c s.1 a, fun s a s' ↦ p s.1 a s'.1⟩

section Chain

variable {p : S → A → S → ℝ} {sbar : S} {U : S → Finset A}

/-- **The absorbing state moves only to itself. Let $S$ be a finite set of states with decidable
equality and a state $\bar s$, $U(s)$ sets of actions, and $p(s, a, s')$ transition probabilities,
nonnegative with row sums $1$ at the pairs with $a \in U(s)$, with $p(\bar s, a, \bar s) = 1$ for
$a \in U(\bar s)$. Then for every $a \in U(\bar s)$, $p(\bar s, a, s')$ is $1$ for $s' = \bar s$ and
$0$ for $s' \ne \bar s$.**

Source: derived here. -/
theorem prob_absorbing_eq (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    {a : A} (ha : a ∈ U sbar) (s' : S) : p sbar a s' = if s' = sbar then 1 else 0 := by
  split_ifs with h
  · rw [h, habs a ha]
  · have hsum := hp1 sbar a ha
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sbar), habs a ha] at hsum
    have h0 : ∑ x ∈ univ.erase sbar, p sbar a x = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hp0 sbar a x ha).1 h0 s'
      (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)

-- from the absorbing state the chain stays there
private theorem chainMatrix_pow_sbar (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    {π : S → A} (hπ : ∀ s, π s ∈ U s) (t : ℕ) (s' : S) :
    (chainMatrix p π ^ t) sbar s' = if s' = sbar then 1 else 0 := by
  induction t generalizing s' with
  | zero =>
    rcases eq_or_ne s' sbar with h | h
    · simp [h]
    · simp [h, h.symm]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    simp [chainMatrix, prob_absorbing_eq hp0 hp1 habs (hπ sbar)]

-- the rows of the powers sum to one
private theorem sum_chainMatrix_pow (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1)
    {π : S → A} (hπ : ∀ s, π s ∈ U s) (t : ℕ) (s : S) :
    ∑ s', (chainMatrix p π ^ t) s s' = 1 := by
  induction t generalizing s with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact hp1 s (π s) (hπ s)

variable [DecidableEq A] {c : S → A → ℝ} {a₀ : S → A}

-- among the nonterminal states, the chain moves as the extended problem on them
private theorem chainMatrix_pow_val (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    {π : S → A} (hπ : ∀ s, π s ∈ U s) (t : ℕ) (s s' : {s // s ≠ sbar}) :
    (chainMatrix p π ^ t) s.1 s'.1 = (transitionMatrix ((reducedMDP p c sbar).extendByCopies
      (fun s ↦ U s.1) (fun s ↦ a₀ s.1)) (fun s ↦ π s.1) ^ t) s s' := by
  induction t generalizing s with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ sbar, pow_succ',
      Matrix.mul_apply, chainMatrix_pow_sbar hp0 hp1 habs hπ]
    simp only [s'.2, ↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ih y]
    simp [chainMatrix, transitionMatrix, MDP.extendByCopies, reducedMDP, copyAction, hπ s.1]

/-- **The problem on the nonterminal states is substochastic. Let $S$ be a finite set of states
with decidable equality and a state $\bar s$, $U(s)$ sets of actions, with decidable equality of
actions, available actions $a_0(s) \in U(s)$, $p(s, a, s')$ transition probabilities, nonnegative
with row sums $1$ at the pairs with $a \in U(s)$, and $\bar c(s, a)$ mean costs. Then the extension
by copies, with the actions $a_0$, of the problem on the states $s \ne \bar s$ is substochastic.**

Source: derived here. -/
theorem substochastic_reduced (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (ha₀ : ∀ s, a₀ s ∈ U s) :
    ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1) (fun s ↦ a₀ s.1)).Substochastic := by
  refine (extendByCopies_spec (M := reducedMDP p c sbar) (fun s ↦ ha₀ s.1)
    (fun (s : {s // s ≠ sbar}) a (s' : {s // s ≠ sbar}) ha ↦ hp0 s.1 a s'.1 ha)
    (fun (s : {s // s ≠ sbar}) a ha ↦ ?_)).1
  have h := hp1 s.1 a ha
  rw [Fintype.sum_eq_add_sum_subtype_ne _ sbar] at h
  have := hp0 s.1 a sbar ha
  change ∑ s' : {s // s ≠ sbar}, p s.1 a s'.1 ≤ 1
  linarith

-- from a nonterminal state, the mass left among the nonterminal states
private theorem sum_transitionMatrix_pow (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    {π : S → A} (hπ : ∀ s, π s ∈ U s) (t : ℕ) (s : {s // s ≠ sbar}) :
    ∑ y, (transitionMatrix ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1)
      (fun s ↦ a₀ s.1)) (fun s ↦ π s.1) ^ t) s y = 1 - (chainMatrix p π ^ t) s.1 sbar := by
  have h := sum_chainMatrix_pow hp1 hπ t s.1
  rw [Fintype.sum_eq_add_sum_subtype_ne _ sbar] at h
  simp_rw [← chainMatrix_pow_val (c := c) (a₀ := a₀) hp0 hp1 habs hπ t s]
  linarith

/-- **Proper policies of the problem with a termination state. Let $S$ be a finite set of states
with decidable equality and a state $\bar s$, $U(s)$ sets of actions, with decidable equality of
actions, available actions $a_0(s) \in U(s)$, $p(s, a, s')$ transition probabilities, nonnegative
with row sums $1$ at the pairs with $a \in U(s)$, with $p(\bar s, a, \bar s) = 1$ for
$a \in U(\bar s)$, and $\bar c(s, a)$ mean costs. Then a stationary policy $\pi$ with
$\pi(s) \in U(s)$ for every state is proper if and only if its restriction to the states
$s \ne \bar s$ is proper in the extension by copies, with the actions $a_0$, of the problem on these
states.**

Source: derived here. -/
theorem isProperPolicy_iff (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (ha₀ : ∀ s, a₀ s ∈ U s) {π : S → A} (hπ : ∀ s, π s ∈ U s) :
    IsProperPolicy p sbar π ↔ ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1)
      (fun s ↦ a₀ s.1)).Proper (fun s ↦ π s.1) := by
  have hM := substochastic_reduced (c := c) (sbar := sbar) hp0 hp1 ha₀
  constructor
  · intro h
    refine proper_of_exists_sum_pow_lt_one hM _ ?_
    have hev : ∀ s : {s // s ≠ sbar}, ∀ᶠ t in atTop,
        ∑ y, (transitionMatrix ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1)
          (fun s ↦ a₀ s.1)) (fun s ↦ π s.1) ^ t) s y < 1 := by
      intro s
      have h1 : Tendsto (fun t ↦ 1 - (chainMatrix p π ^ t) s.1 sbar) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h s.1)
      filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with t ht
      rwa [sum_transitionMatrix_pow hp0 hp1 habs hπ]
    exact (Filter.eventually_all.2 hev).exists
  · intro h s
    by_cases hs : s = sbar
    · subst hs
      simp only [chainMatrix_pow_sbar hp0 hp1 habs hπ, ↓reduceIte]
      exact tendsto_const_nhds
    · set M1 : MDP {s // s ≠ sbar} A ℝ := ⟨fun _ _ ↦ 1, ((reducedMDP p c sbar).extendByCopies
        (fun s ↦ U s.1) (fun s ↦ a₀ s.1)).prob⟩
      have hS := tendsto_sum_pow_mulVec (M := M1) hM h
      have hd := (hS.comp (tendsto_add_atTop_nat 1)).sub hS
      rw [sub_self] at hd
      have hcoord := (continuous_apply (⟨s, hs⟩ : {s // s ≠ sbar})).tendsto _ |>.comp hd
      have hlim : Tendsto (fun t ↦ 1 - (chainMatrix p π ^ t) s sbar) atTop (𝓝 0) := by
        refine hcoord.congr fun t ↦ ?_
        simp only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left]
        rw [← sum_transitionMatrix_pow (c := c) (a₀ := a₀) hp0 hp1 habs hπ t ⟨s, hs⟩]
        simp [M1, mulVec, dotProduct, transitionMatrix]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

/-- **Expected costs from a nonterminal state. Let $S$ be a finite set of states with decidable
equality and a state $\bar s$, $U(s)$ sets of actions, with decidable equality of actions, an action
$a_0(s)$ at every state, $p(s, a, s')$ transition probabilities, nonnegative with row sums $1$ at
the pairs with $a \in U(s)$, with $p(\bar s, a, \bar s) = 1$ for $a \in U(\bar s)$, and
$\bar c(s, a)$ mean costs, with $\bar c(\bar s, a) = 0$ for $a \in U(\bar s)$. For a stationary
policy $\pi$ with $\pi(s) \in U(s)$ for every state, a time $T$ and a state $s \ne \bar s$, the
expected cost $\sum_{t=0}^{T} (P_\pi^t \bar c_\pi)(s)$ is minus the total reward of the first
$T + 1$ steps from $s$ of the restriction of $\pi$ in the extension by copies, with the actions
$a_0$, of the problem on the states $s \ne \bar s$.**

Source: derived here. -/
theorem sum_cost_val (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hc : ∀ a ∈ U sbar, c sbar a = 0) {π : S → A} (hπ : ∀ s, π s ∈ U s) (T : ℕ)
    (s : {s // s ≠ sbar}) :
    (∑ t ∈ range (T + 1), chainMatrix p π ^ t *ᵥ fun s' ↦ c s' (π s')) s.1 =
      -((policyBellman ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1)
        (fun s ↦ a₀ s.1)) 1 (fun s ↦ π s.1))^[T + 1] 0) s := by
  rw [policyBellman_iterate_zero, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ sbar, hc _ (hπ sbar), mul_zero, zero_add,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [chainMatrix_pow_val (c := c) (a₀ := a₀) hp0 hp1 habs hπ t s y]
  simp [MDP.extendByCopies, reducedMDP, copyAction, hπ y.1]

omit [DecidableEq A] in
-- from the absorbing state the expected costs vanish
private theorem sum_cost_sbar (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hc : ∀ a ∈ U sbar, c sbar a = 0) {π : S → A} (hπ : ∀ s, π s ∈ U s) (T : ℕ) :
    (∑ t ∈ range (T + 1), chainMatrix p π ^ t *ᵥ fun s' ↦ c s' (π s')) sbar = 0 := by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  simp only [mulVec, dotProduct, chainMatrix_pow_sbar hp0 hp1 habs hπ, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hc _ (hπ sbar)

/-- **Cost to go of a proper policy. Let $S$ be a finite set of states with decidable equality and a
state $\bar s$, $U(s)$ sets of actions, with decidable equality of actions, available actions
$a_0(s) \in U(s)$, $p(s, a, s')$ transition probabilities, nonnegative with row sums $1$ at the
pairs with $a \in U(s)$, with $p(\bar s, a, \bar s) = 1$ for $a \in U(\bar s)$, and $\bar c(s, a)$
mean costs, with $\bar c(\bar s, a) = 0$ for $a \in U(\bar s)$. For a proper stationary policy $\pi$
with $\pi(s) \in U(s)$ for every state: $V^\pi(\bar s) = 0$, and for every $s \ne \bar s$,
$V^\pi(s)$ is the real number $-v(s)$, where $v$ is the value of the restriction of $\pi$ in the
extension by copies, with the actions $a_0$, of the problem on the states $s \ne \bar s$.**

Source: derived here. -/
theorem costToGo_of_isProperPolicy (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hc : ∀ a ∈ U sbar, c sbar a = 0) (ha₀ : ∀ s, a₀ s ∈ U s) {π : S → A}
    (hπ : ∀ s, π s ∈ U s) (hprop : IsProperPolicy p sbar π) :
    costToGo p c π sbar = 0 ∧ ∀ s : {s // s ≠ sbar},
      costToGo p c π s.1 = ((-sspValue ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1)
        (fun s ↦ a₀ s.1)) (fun s ↦ π s.1) s : ℝ) : EReal) := by
  refine ⟨?_, fun s ↦ ?_⟩
  · simp only [costToGo, sum_cost_sbar hp0 hp1 habs hc hπ, EReal.coe_zero]
    exact limsup_const 0
  · have hM := substochastic_reduced (c := c) (sbar := sbar) hp0 hp1 ha₀
    have hP := (isProperPolicy_iff (c := c) hp0 hp1 habs ha₀ hπ).1 hprop
    have hS := ((continuous_apply s).tendsto _).comp
      ((tendsto_sum_pow_mulVec hM hP).comp (tendsto_add_atTop_nat 1))
    have hT : Tendsto (fun T : ℕ ↦
        (((∑ t ∈ range (T + 1), chainMatrix p π ^ t *ᵥ fun s' ↦ c s' (π s')) s.1 : ℝ) : EReal))
        atTop (𝓝 ((-sspValue ((reducedMDP p c sbar).extendByCopies (fun s ↦ U s.1)
          (fun s ↦ a₀ s.1)) (fun s ↦ π s.1) s : ℝ) : EReal)) := by
      refine (EReal.continuous_coe_iff.2 continuous_id).tendsto _ |>.comp (hS.neg.congr fun T ↦ ?_)
      have e := sum_cost_val (a₀ := a₀) hp0 hp1 habs hc hπ T s
      rw [policyBellman_iterate_zero] at e
      exact e.symm
    exact hT.limsup_eq

omit [DecidableEq A] in
/-- **Cost to go from the absorbing state. Let $S$ be a finite set of states
with decidable equality and a state $\bar s$, $U(s)$ sets of actions, and $p(s, a, s')$ transition
probabilities, nonnegative with row sums $1$ at the pairs with $a \in U(s)$, with
$p(\bar s, a, \bar s) = 1$ for $a \in U(\bar s)$, and let $\bar c(s, a)$ be mean costs with
$\bar c(\bar s, a) = 0$ for $a \in U(\bar s)$. Then every stationary policy $\pi$ with
$\pi(s) \in U(s)$ for every state has $V^\pi(\bar s) = 0$.**

Source: derived here. -/
theorem costToGo_sbar (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hc : ∀ a ∈ U sbar, c sbar a = 0) {π : S → A} (hπ : ∀ s, π s ∈ U s) :
    costToGo p c π sbar = 0 := by
  simp only [costToGo, sum_cost_sbar hp0 hp1 habs hc hπ, EReal.coe_zero]
  exact limsup_const 0

end Chain

end Cslib.Algorithms.Lean.MarkovDecision
