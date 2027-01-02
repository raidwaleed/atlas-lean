/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ActionGapRates

/-!
# Error of in-place value iteration and of its greedy policy

Value iteration on action values replaces every entry $Q(s, a)$ by
$r(s, a) + \gamma \sum_{s'} p(s' \mid s, a) \max_{a'} Q(s', a')$. Done in place, the pairs are
taken one after the other and each update already uses the entries updated before it. How fast
does this approach the optimal action values, and how good is a policy that is greedy for the
result?

**Setting.** $M$ is a Markov decision process with finitely many states, a finite nonempty set of
actions, real rewards $r(s, a)$ and stochastic transition probabilities $p(s' \mid s, a)$;
$0 \le \gamma < 1$; $V^*$ is the optimal value and
$Q^*(s, a) = r(s, a) + \gamma \sum_{s'} p(s' \mid s, a) V^*(s')$. For a set $K$ of pairs, an
in-place sweep over $K$ takes the pairs of $K$ one after the other, in the order of a list that
contains each pair of $K$ and no other pair, and replaces the entry of each by its backup computed
from the current table. Successive sweeps may take the pairs in different orders.

* `MDP.inPlaceUpdate`, `MDP.inPlaceSweep`, `MDP.inPlaceSweeps`: the update of one entry, the
  in-place sweep along a list of pairs, and successive in-place sweeps, each along its own list.
* `MDP.abs_inPlaceSweeps_sub_le`, `MDP.sup'_abs_inPlaceSweeps_sub_le`: if $Q = Q^*$ outside $K$,
  then $N$ in-place sweeps over $K$, each in any order, end with a table $Q_N$ such that
  $\lVert Q_N - Q^* \rVert \le \gamma^N \lVert Q - Q^* \rVert$, norms being maxima over the pairs.
* `MDP.inPlaceSweeps_const`, `MDP.abs_iterate_inPlaceSweep_sub_le`: the same bound when every sweep
  takes the pairs in the same order; the $N$ sweeps are then the $N$-th iterate of one sweep.
* `MDP.optimalValue_sub_policyValue_le_of_greedy`: if $|Q - Q^*| \le \beta$ at every pair and the
  policy $\pi$ chooses in every state an action that maximizes $Q(s, \cdot)$, then
  $0 \le V^*(s) - V^\pi(s) \le 2\beta/(1 - \gamma)$ at every state.

**Reading.** An entry updated late in a sweep uses entries already updated in the same sweep, but
its error is still at most $\gamma$ times the maximum of the errors before the sweep: in-place
sweeps contract as fast as simultaneous ones. The order of the pairs, which may change from one
sweep to the next, does not matter for the bound; the tables themselves depend on it.
The second statement is the action-gap bound with the discounted state distribution of mass $1$.

## References

* [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning in Finite MDPs: PAC Analysis*
  (p. 2420, Propositions 3 and 4)][strehl2009pac] (not read; unverified)
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]

namespace MDP

/-- **The in-place update of one entry: for a Markov decision process $M$ with finitely many states,
a finite nonempty set of actions, both with decidable equality, real rewards $r(s, a)$ and real
transition probabilities $p(s' \mid s, a)$, a real $\gamma$, a real table $Q$ on the state-action
pairs and a pair $(s, a)$, the table equal to $Q$ except at $(s, a)$, where it is
$r(s, a) + \gamma \sum_{s'} p(s' \mid s, a) \max_{a'} Q(s', a')$.**

Source: introduced here as notation. -/
noncomputable def inPlaceUpdate (M : MDP S A ℝ) (γ : ℝ) (Q : S → A → ℝ) (p : S × A) :
    S → A → ℝ :=
  fun y v => if (y, v) = p then qValue M γ (fun s' => univ.sup' univ_nonempty (Q s')) p.1 p.2
    else Q y v

/-- **The in-place sweep along a list of pairs: for a Markov decision process $M$ with finitely many
states, a finite nonempty set of actions, both with decidable equality, real rewards and real
transition probabilities, a real $\gamma$, a list $\ell$ of state-action pairs and a real table $Q$,
the table obtained from $Q$ by taking the pairs of $\ell$ one after the other and replacing the
entry $Q(s, a)$ of each by $r(s, a) + \gamma \sum_{s'} p(s' \mid s, a) \max_{a'} Q(s', a')$,
computed from the current table; the entries of the pairs not in $\ell$ do not change.**

Source: introduced here; in-place updates of value iteration, here along a list of pairs. -/
noncomputable def inPlaceSweep (M : MDP S A ℝ) (γ : ℝ) (ℓ : List (S × A)) (Q : S → A → ℝ) :
    S → A → ℝ :=
  ℓ.foldl (inPlaceUpdate M γ) Q

/-- **Successive in-place sweeps: for a Markov decision process $M$ with finitely many states, a
finite nonempty set of actions, both with decidable equality, real rewards and real transition
probabilities, a real $\gamma$, a sequence $\ell_0, \ell_1, \dots$ of lists of state-action pairs, a
real table $Q$ and a number $N$, the table obtained from $Q$ by the in-place sweep along $\ell_0$,
then the one along $\ell_1$, and so on up to $\ell_{N-1}$; for $N = 0$ it is $Q$.**

Source: introduced here as notation. -/
noncomputable def inPlaceSweeps (M : MDP S A ℝ) (γ : ℝ) (ℓ : ℕ → List (S × A)) (Q : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => Q
  | N + 1 => inPlaceSweep M γ (ℓ N) (inPlaceSweeps M γ ℓ Q N)

variable {M : MDP S A ℝ} {γ : ℝ}

/-- **Successive in-place sweeps along one list are the iterates of its sweep: for a Markov
decision process with finitely many states, a finite nonempty set of actions, both with decidable
equality, real rewards and real transition probabilities, a real $\gamma$, a list $\ell$ of
state-action pairs, a real table $Q$ and every $N$, the table after the $N$ sweeps along the lists
$\ell_n = \ell$ is the $N$-th iterate of the in-place sweep along $\ell$, applied to $Q$.**

Source: derived here. -/
theorem inPlaceSweeps_const (ℓ : List (S × A)) (Q : S → A → ℝ) (N : ℕ) :
    inPlaceSweeps M γ (fun _ => ℓ) Q N = (inPlaceSweep M γ ℓ)^[N] Q := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', ← ih]; rfl

omit [Fintype S] [DecidableEq S] [DecidableEq A] in
-- The maxima of two tables over the actions differ by at most their largest difference.
private theorem abs_sup'_sub_sup'_le {Q Q' : S → A → ℝ} {e : ℝ} (h : ∀ s a, |Q s a - Q' s a| ≤ e)
    (s : S) : |univ.sup' univ_nonempty (Q s) - univ.sup' univ_nonempty (Q' s)| ≤ e := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine sup'_le _ _ fun a _ => ?_
    have := (abs_sub_le_iff.1 (h s a)).1
    have h2 : Q' s a ≤ univ.sup' univ_nonempty (Q' s) := le_sup' (Q' s) (mem_univ a)
    linarith
  · rw [sub_le_iff_le_add]
    refine sup'_le _ _ fun a _ => ?_
    have := (abs_sub_le_iff.1 (h s a)).2
    have h2 : Q s a ≤ univ.sup' univ_nonempty (Q s) := le_sup' (Q s) (mem_univ a)
    linarith

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

include hM hγ0 hγ1

-- One update keeps every error at most `e` and makes the error of the updated entry at most `γ e`.
private theorem abs_inPlaceUpdate_sub_le {Q : S → A → ℝ} {e : ℝ}
    (h : ∀ s a, |Q s a - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤ e) (p : S × A) :
    (∀ s a, |inPlaceUpdate M γ Q p s a - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤ e) ∧
      |inPlaceUpdate M γ Q p p.1 p.2 - qValue M γ (optimalValue M γ hM hγ0 hγ1) p.1 p.2| ≤
        γ * e := by
  set V := optimalValue M γ hM hγ0 hγ1
  have hV : ∀ s, univ.sup' univ_nonempty (qValue M γ V s) = V s := fun s =>
    congrFun (bellman_optimalValue hM hγ0 hγ1) s
  have hmax : ∀ s', |univ.sup' univ_nonempty (Q s') - V s'| ≤ e := fun s' => by
    rw [← hV s']
    exact abs_sup'_sub_sup'_le h s'
  have hnew : |qValue M γ (fun s' => univ.sup' univ_nonempty (Q s')) p.1 p.2 -
      qValue M γ V p.1 p.2| ≤ γ * e := abs_qValue_sub_le hM hγ0 hmax p.1 p.2
  have he : 0 ≤ e := (abs_nonneg _).trans (h p.1 p.2)
  have hγe : γ * e ≤ e := mul_le_of_le_one_left he hγ1.le
  refine ⟨fun s a => ?_, ?_⟩
  · unfold inPlaceUpdate
    split_ifs with hp
    · rw [← hp] at hnew ⊢
      exact hnew.trans hγe
    · exact h s a
  · unfold inPlaceUpdate
    rw [ite_eq_left rfl]
    exact hnew

-- Along a list, every error stays at most `e`, the entries of the list end with error at most
-- `γ e`, and the other entries do not change.
private theorem abs_foldl_inPlaceUpdate_sub_le (ℓ : List (S × A)) {Q : S → A → ℝ} {e : ℝ}
    (h : ∀ s a, |Q s a - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤ e) :
    (∀ s a, |ℓ.foldl (inPlaceUpdate M γ) Q s a -
        qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤ e) ∧
      (∀ s a, (s, a) ∈ ℓ → |ℓ.foldl (inPlaceUpdate M γ) Q s a -
        qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤ γ * e) ∧
      (∀ s a, (s, a) ∉ ℓ → ℓ.foldl (inPlaceUpdate M γ) Q s a = Q s a) := by
  induction ℓ generalizing Q with
  | nil => exact ⟨h, fun s a h' => absurd h' List.not_mem_nil, fun _ _ _ => rfl⟩
  | cons p ℓ ih =>
    obtain ⟨h1, h2⟩ := abs_inPlaceUpdate_sub_le hM hγ0 hγ1 h p
    obtain ⟨i1, i2, i3⟩ := ih h1
    simp only [List.foldl_cons]
    refine ⟨i1, fun s a hsa => ?_, fun s a hsa => ?_⟩
    · by_cases hl : (s, a) ∈ ℓ
      · exact i2 s a hl
      · have hp : (s, a) = p := by
          rcases List.mem_cons.1 hsa with h' | h'
          · exact h'
          · exact absurd h' hl
        rw [i3 s a hl]
        subst hp
        exact h2
    · have hl : (s, a) ∉ ℓ := fun h' => hsa (List.mem_cons_of_mem _ h')
      have hp : (s, a) ≠ p := fun h' => hsa (h' ▸ List.mem_cons_self)
      rw [i3 s a hl]
      unfold inPlaceUpdate
      rw [ite_eq_right hp]

/-- **In-place value iteration contracts, for any order of the pairs in each sweep: let $M$ be a
Markov decision process with finitely many states, a finite nonempty set of actions, both with
decidable equality, real rewards $r(s, a)$ and transition probabilities $p(s' \mid s, a)$ that are
nonnegative and sum to $1$, let $0 \le \gamma < 1$, $V^*$ the optimal value and
$Q^*(s, a) = r(s, a) + \gamma \sum_{s'} p(s' \mid s, a) V^*(s')$. Let $K$ be a set of state-action
pairs, $\ell_0, \ell_1, \dots$ lists, each of which contains each pair of $K$ and no other pair, in
any order, and $Q$ a real table with $Q = Q^*$ outside $K$ and $|Q(s, a) - Q^*(s, a)| \le e$ at
every pair. Then for every $N$ the table $Q_N$ obtained from $Q$ by the in-place sweeps along
$\ell_0, \dots, \ell_{N-1}$ satisfies $|Q_N(s, a) - Q^*(s, a)| \le \gamma^N e$ at every pair.**

Source: derived here. Proposition 4 of [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement
Learning in Finite MDPs: PAC Analysis* (p. 2420)][strehl2009pac] (not read; unverified) gives the
number of iterations of value iteration with simultaneous updates. -/
theorem abs_inPlaceSweeps_sub_le {K : Finset (S × A)} {ℓ : ℕ → List (S × A)}
    (hℓ : ∀ n p, p ∈ ℓ n ↔ p ∈ K) {Q : S → A → ℝ}
    (hQK : ∀ s a, (s, a) ∉ K → Q s a = qValue M γ (optimalValue M γ hM hγ0 hγ1) s a) {e : ℝ}
    (hQ : ∀ s a, |Q s a - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤ e) (N : ℕ) (s : S)
    (a : A) :
    |inPlaceSweeps M γ ℓ Q N s a - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤
      γ ^ N * e := by
  -- the entries outside `K` stay exact, and the largest error shrinks by `γ` at each sweep
  suffices H : (∀ s a, (s, a) ∉ K →
      inPlaceSweeps M γ ℓ Q N s a = qValue M γ (optimalValue M γ hM hγ0 hγ1) s a) ∧
      ∀ s a, |inPlaceSweeps M γ ℓ Q N s a - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤
        γ ^ N * e from H.2 s a
  have he : 0 ≤ e := (abs_nonneg _).trans (hQ s a)
  induction N with
  | zero => exact ⟨hQK, fun s a => by simpa [inPlaceSweeps] using hQ s a⟩
  | succ N ih =>
    obtain ⟨hK, hN⟩ := ih
    obtain ⟨-, i2, i3⟩ := abs_foldl_inPlaceUpdate_sub_le hM hγ0 hγ1 (ℓ N) hN
    have h2 : ∀ s a, (s, a) ∉ K →
        inPlaceSweeps M γ ℓ Q (N + 1) s a =
          qValue M γ (optimalValue M γ hM hγ0 hγ1) s a := fun s a h =>
      (i3 s a fun h' => h ((hℓ N _).1 h')).trans (hK s a h)
    refine ⟨h2, fun s a => ?_⟩
    rw [pow_succ', mul_assoc]
    by_cases h : (s, a) ∈ K
    · exact i2 s a ((hℓ N _).2 h)
    · rw [h2 s a h, sub_self, abs_zero]
      positivity

/-- **In-place value iteration contracts in the max norm, for any order of the pairs in each sweep:
let $M$ be a Markov decision process with a finite nonempty set of states, a finite nonempty set of
actions, both with decidable equality, real rewards $r(s, a)$ and transition probabilities
$p(s' \mid s, a)$ that are nonnegative and sum to $1$, let $0 \le \gamma < 1$, $V^*$ the optimal
value and $Q^*(s, a) = r(s, a) + \gamma \sum_{s'} p(s' \mid s, a) V^*(s')$. Let $K$ be a set of
state-action pairs, $\ell_0, \ell_1, \dots$ lists, each of which contains each pair of $K$ and no
other pair, in any order, and $Q$ a real table with $Q = Q^*$ outside $K$. Then for every $N$ the
table $Q_N$ obtained from $Q$ by the in-place sweeps along $\ell_0, \dots, \ell_{N-1}$ satisfies
$\lVert Q_N - Q^* \rVert \le \gamma^N \lVert Q - Q^* \rVert$, with
$\lVert F \rVert = \max_{(s, a)} |F(s, a)|$.**

Source: derived here. -/
theorem sup'_abs_inPlaceSweeps_sub_le [Nonempty S] {K : Finset (S × A)}
    {ℓ : ℕ → List (S × A)} (hℓ : ∀ n p, p ∈ ℓ n ↔ p ∈ K) {Q : S → A → ℝ}
    (hQK : ∀ s a, (s, a) ∉ K → Q s a = qValue M γ (optimalValue M γ hM hγ0 hγ1) s a) (N : ℕ) :
    univ.sup' univ_nonempty (fun p : S × A => |inPlaceSweeps M γ ℓ Q N p.1 p.2 -
        qValue M γ (optimalValue M γ hM hγ0 hγ1) p.1 p.2|) ≤
      γ ^ N * univ.sup' univ_nonempty (fun p : S × A =>
        |Q p.1 p.2 - qValue M γ (optimalValue M γ hM hγ0 hγ1) p.1 p.2|) :=
  sup'_le _ _ fun p _ => abs_inPlaceSweeps_sub_le hM hγ0 hγ1 hℓ hQK
    (fun s a => le_sup' (fun p : S × A =>
      |Q p.1 p.2 - qValue M γ (optimalValue M γ hM hγ0 hγ1) p.1 p.2|) (mem_univ (s, a))) N p.1 p.2

/-- **In-place value iteration contracts, with the same order in every sweep: let $M$ be a Markov
decision process with finitely many states, a finite nonempty set of actions, both with decidable
equality, real rewards $r(s, a)$ and transition probabilities $p(s' \mid s, a)$ that are nonnegative
and sum to $1$, let $0 \le \gamma < 1$, $V^*$ the optimal value and
$Q^*(s, a) = r(s, a) + \gamma \sum_{s'} p(s' \mid s, a) V^*(s')$. Let $K$ be a set of state-action
pairs, $\ell$ a list that contains each pair of $K$ and no other pair, in any order, and $Q$ a real
table with $Q = Q^*$ outside $K$ and $|Q(s, a) - Q^*(s, a)| \le e$ at every pair. Then for every $N$
the table $Q_N$ obtained from $Q$ by $N$ in-place sweeps along $\ell$ satisfies
$|Q_N(s, a) - Q^*(s, a)| \le \gamma^N e$ at every pair.**

Source: derived here, from the bound for any order of the pairs in each sweep. -/
theorem abs_iterate_inPlaceSweep_sub_le {K : Finset (S × A)} {ℓ : List (S × A)}
    (hℓ : ∀ p, p ∈ ℓ ↔ p ∈ K) {Q : S → A → ℝ}
    (hQK : ∀ s a, (s, a) ∉ K → Q s a = qValue M γ (optimalValue M γ hM hγ0 hγ1) s a) {e : ℝ}
    (hQ : ∀ s a, |Q s a - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤ e) (N : ℕ) (s : S)
    (a : A) :
    |(inPlaceSweep M γ ℓ)^[N] Q s a - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤
      γ ^ N * e := by
  rw [← inPlaceSweeps_const]
  exact abs_inPlaceSweeps_sub_le hM hγ0 hγ1 (fun _ => hℓ) hQK hQ N s a

omit [DecidableEq S] [DecidableEq A] in
/-- **The loss of a policy greedy for approximate action values: let $M$ be a Markov decision
process with finitely many states, a finite nonempty set of actions, real rewards $r(s, a)$ and
transition probabilities $p(s' \mid s, a)$ that are nonnegative and sum to $1$, let
$0 \le \gamma < 1$, $V^*$ the optimal value and
$Q^*(s, a) = r(s, a) + \gamma \sum_{s'} p(s' \mid s, a) V^*(s')$. If a real table $Q$ satisfies
$|Q(s, a) - Q^*(s, a)| \le \beta$ at every pair and a deterministic stationary policy $\pi$
chooses in every state $s$ an action that maximizes $Q(s, \cdot)$, then
$0 \le V^*(s) - V^\pi(s) \le 2\beta/(1 - \gamma)$ at every state $s$.**

Source: Proposition 3 of [A. L. Strehl, L. Li and M. L. Littman, *Reinforcement Learning in Finite
MDPs: PAC Analysis* (p. 2420)][strehl2009pac] (not read; unverified). The proof is derived here
from the bound by the discounted state distribution of the greedy policy in the action-gap
theorem, whose total mass is $1$. -/
theorem optimalValue_sub_policyValue_le_of_greedy {Q : S → A → ℝ} {β : ℝ}
    (hQ : ∀ s a, |Q s a - qValue M γ (optimalValue M γ hM hγ0 hγ1) s a| ≤ β) {π : S → A}
    (hπ : ∀ s a, Q s a ≤ Q s (π s)) (s : S) :
    0 ≤ optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ∧
      optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤ 2 * β / (1 - γ) := by
  classical
  refine ⟨sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 π s), ?_⟩
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hQ s (π s))
  obtain ⟨-, h2⟩ := optimalValue_sub_policyValue_le_actionGap hM hγ0 hγ1
    (Qh := fun p => Q p.1 p.2) (ε := β)
    (fun s a => by rw [optimalQ_eq_qValue hM hγ0 hγ1]; exact hQ s a) (π := π)
    (fun s b => hπ s b)
  have hd : ∑ x ∈ univ.filter (fun x => optimalQ M γ hM hγ0 hγ1 (x, π x) <
      optimalValue M γ hM hγ0 hγ1 x),
      Simplex.visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1 s x ≤ 1 := by
    rw [← Simplex.sum_visitation (transitionMatrix_mem_rowStochastic hM π) hγ0 hγ1 s]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
      Simplex.visitation_nonneg _ hγ0 hγ1 s x
  have hc : 0 ≤ 2 * β / (1 - γ) := div_nonneg (by linarith) (by linarith)
  exact (h2 s).1.trans ((mul_le_mul_of_nonneg_left hd hc).trans (le_of_eq (mul_one _)))

end MDP

end Cslib.Algorithms.Lean.MarkovDecision
