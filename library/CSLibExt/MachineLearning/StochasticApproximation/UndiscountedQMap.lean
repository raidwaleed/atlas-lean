/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ShortestPathOptimalCost
public import Mathlib.Topology.Order.Lattice
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The undiscounted Q-learning map

In a stochastic shortest path problem with a cost-free absorbing state $\bar s$ and finite
nonempty sets $U(s)$ of available actions, undiscounted Q-learning on the pairs $(s, a)$ with
$a \in U(s)$ and $s \ne \bar s$ iterates the map
$$
(Hq)(s, a) = \bar c(s, a) + \sum_{s'} p(s, a, s')\, m(q, s'),
$$
where $m(q, \bar s) = 0$ and $m(q, s') = \min_{a' \in U(s')} q(s', a')$ for $s' \ne \bar s$.

* `minNonterminal`, `abs_minNonterminal_le`, `measurable_minNonterminal`: the summary $m$.
* `abs_inf'_sub_inf'_le`: minima differ by at most the largest difference.
* `undiscountedQMap`, `measurable_undiscountedQMap`: the map $H$.
* `undiscountedQMap_optimalCostQ`: when some policy is proper and every improper one has an
  infinite cost to go from some state, $Q^*$ is the only fixed point of $H$.

## Proof

$H(Q^*) = Q^*$ follows from `optimalCostToGo_spec` and `optimalCostQ_eq`. A fixed point $y$ of $H$
gives the solution $W(s) = -m(y, s)$ of the Bellman equation of `optimalCostToGo_spec`, which is
unique, so $W = -V^*$ and $y = Q^*$.
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory

open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.QLearning

variable {S A : Type*} [Fintype S] [DecidableEq S] {sbar : S} {U : S → Finset A}

omit [Fintype S] in
/-- **Summary at a state for the nonterminal pairs. For a set of states with decidable equality
and a state $\bar s$, finite nonempty sets $U(s)$ of actions, and a vector $q$ indexed by the
pairs $(s, a)$ with $a \in U(s)$ and $s \ne \bar s$: the value $0$ at $\bar s$, and
$\min_{a \in U(s)} q(s, a)$ at a state $s \ne \bar s$.**

Source: introduced here, as notation. -/
noncomputable def minNonterminal (sbar : S) (U : S → Finset A) (hU : ∀ s, (U s).Nonempty)
    (q : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ) (s : S) : ℝ :=
  if h : s = sbar then 0 else (U s).attach.inf' (hU s).attach fun a ↦ q ⟨⟨(s, a.1), a.2⟩, h⟩

/-- **Minima of two families differ by at most the largest difference. For a nonempty finite set
$t$ and real families $f$ and $g$ on it with $|f(i) - g(i)| \le r$ for every $i \in t$:
$|\min_t f - \min_t g| \le r$.**

Source: derived here. -/
theorem abs_inf'_sub_inf'_le {ι : Type*} {t : Finset ι} (ht : t.Nonempty) {f g : ι → ℝ}
    {r : ℝ} (h : ∀ i ∈ t, |f i - g i| ≤ r) : |t.inf' ht f - t.inf' ht g| ≤ r := by
  rw [abs_le]
  constructor
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image t f ht
    have h1 : t.inf' ht f = f i := le_antisymm (Finset.inf'_le _ hi) (Finset.le_inf' _ _ hmin)
    have h2 := Finset.inf'_le g hi
    have h3 := (abs_le.1 (h i hi)).1
    linarith
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image t g ht
    have h1 : t.inf' ht g = g i := le_antisymm (Finset.inf'_le _ hi) (Finset.le_inf' _ _ hmin)
    have h2 := Finset.inf'_le f hi
    have h3 := (abs_le.1 (h i hi)).2
    linarith

omit [Fintype S] in
/-- **The summary is bounded by the maximum norm. For a set of states with decidable equality and
a state $\bar s$, finite nonempty sets $U(s)$ of actions with finitely many pairs, a vector $q$
indexed by the pairs $(s, a)$ with $a \in U(s)$ and $s \ne \bar s$, and a state $s$:
$|m(q, s)| \le \max_j |q(j)|$.**

Source: derived here. -/
theorem abs_minNonterminal_le [Fintype {p : S × A // p.2 ∈ U p.1}]
    (hU : ∀ s, (U s).Nonempty) (q : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ)
    (s : S) : |minNonterminal sbar U hU q s| ≤ ‖q‖ := by
  unfold minNonterminal
  split_ifs with h
  · simp
  · have h0 : (U s).attach.inf' (hU s).attach (fun _ ↦ (0 : ℝ)) = 0 := by
      obtain ⟨a, ha⟩ := (hU s).attach
      exact le_antisymm (Finset.inf'_le _ ha) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
    have := abs_inf'_sub_inf'_le (hU s).attach (g := fun _ ↦ (0 : ℝ))
      (f := fun a ↦ q ⟨⟨(s, a.1), a.2⟩, h⟩) (r := ‖q‖) fun a _ ↦ by
        rw [sub_zero, ← Real.norm_eq_abs]
        exact norm_le_pi_norm q _
    rwa [h0, sub_zero] at this

omit [Fintype S] in
/-- **The summary is measurable. For a set of states with decidable equality and a state
$\bar s$, finite nonempty sets $U(s)$ of actions with finitely many pairs, and a state $s$: the
summary $q \mapsto m(q, s)$ is measurable.**

Source: derived here. -/
theorem measurable_minNonterminal [Finite {p : S × A // p.2 ∈ U p.1}]
    (hU : ∀ s, (U s).Nonempty) (s : S) :
    Measurable fun q : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ ↦
      minNonterminal sbar U hU q s := by
  unfold minNonterminal
  split_ifs with h
  · exact measurable_const
  · exact (Continuous.finset_inf'_apply (hU s).attach
      (f := fun (a : {x // x ∈ U s}) (q : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ) ↦
        q ⟨⟨(s, a.1), a.2⟩, h⟩) fun a _ ↦ continuous_apply _).measurable

omit [Fintype S] [DecidableEq S] in
-- a minimum over the attached elements is the minimum over the set
private theorem inf'_attach_eq {ι : Type*} {t : Finset ι} (ht : t.Nonempty) (f : ι → ℝ) :
    t.attach.inf' ht.attach (fun a ↦ f a.1) = t.inf' ht f := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun a ha ↦ Finset.inf'_le (fun b : {x // x ∈ t} ↦ f b.1)
      (Finset.mem_attach t ⟨a, ha⟩)
  · exact Finset.le_inf' _ _ fun a _ ↦ Finset.inf'_le f a.2

/-- **The undiscounted Q-learning map on the nonterminal pairs. For a finite set of states with
decidable equality and a state $\bar s$, finite nonempty sets $U(s)$ of actions, transition
probabilities $p(s, a, s')$ and mean costs $\bar c(s, a)$: the map sending a vector $q$ indexed by
the pairs $(s, a)$ with $a \in U(s)$ and $s \ne \bar s$ to
$(Hq)(s, a) = \bar c(s, a) + \sum_{s'} p(s, a, s') m(q, s')$, where $m(q, \bar s) = 0$ and
$m(q, s') = \min_{a' \in U(s')} q(s', a')$ for $s' \ne \bar s$.**

Source: introduced here, as notation. -/
noncomputable def undiscountedQMap (sbar : S) (U : S → Finset A) (hU : ∀ s, (U s).Nonempty)
    (p : S → A → S → ℝ) (c : S → A → ℝ)
    (q : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ)
    (j : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar}) : ℝ :=
  c j.1.1.1 j.1.1.2 + ∑ s', p j.1.1.1 j.1.1.2 s' * minNonterminal sbar U hU q s'

omit [Fintype S] in
/-- **The undiscounted Q-learning map is measurable. For a finite set of states with decidable
equality and a state $\bar s$, finite nonempty sets $U(s)$ of actions with finitely many pairs,
transition probabilities $p(s, a, s')$ and mean costs $\bar c(s, a)$: the map $H$ is measurable.**

Source: derived here. -/
theorem measurable_undiscountedQMap [Fintype S] [Finite {p : S × A // p.2 ∈ U p.1}]
    (hU : ∀ s, (U s).Nonempty) (p : S → A → S → ℝ) (c : S → A → ℝ) :
    Measurable (undiscountedQMap sbar U hU p c) :=
  measurable_pi_iff.2 fun _ ↦ measurable_const.add (Finset.measurable_sum _ fun s' _ ↦
    (measurable_minNonterminal hU s').const_mul _)

/-- **The optimal action costs are the only fixed point of the undiscounted Q-learning map. Let
$S$ be a finite set of states with decidable equality and a state $\bar s$, $U(s)$ finite nonempty
sets of actions, $p(s, a, s')$ transition probabilities, nonnegative with row sums $1$ at the pairs
with $a \in U(s)$, with $p(\bar s, a, \bar s) = 1$, and $\bar c(s, a)$ mean costs with
$\bar c(\bar s, a) = 0$, for $a \in U(\bar s)$. Suppose that some stationary policy with available
actions is proper and that every such policy which is not proper has $V^\pi(s) = +\infty$ for at
least one state $s$. Then the optimal cost to go $V^*$ is finite, $Q^*(\bar s, a) = 0$ for
$a \in U(\bar s)$, and the restriction of $Q^*$ to the pairs $(s, a)$ with $s \ne \bar s$ is a fixed
point of the undiscounted Q-learning map $H$, and the only one.**

Source: derived here. -/
theorem undiscountedQMap_optimalCostQ (hU : ∀ s, (U s).Nonempty) {p : S → A → S → ℝ}
    {c : S → A → ℝ} (hp0 : ∀ s a s', a ∈ U s → 0 ≤ p s a s')
    (hp1 : ∀ s a, a ∈ U s → ∑ s', p s a s' = 1) (habs : ∀ a ∈ U sbar, p sbar a sbar = 1)
    (hc : ∀ a ∈ U sbar, c sbar a = 0)
    (hsome : ∃ π : S → A, (∀ s, π s ∈ U s) ∧ IsProperPolicy p sbar π)
    (himp : ∀ π : S → A, (∀ s, π s ∈ U s) → ¬ IsProperPolicy p sbar π →
      ∃ s, costToGo p c π s = ⊤) :
    (∀ s, optimalCostToGo p c U s ≠ ⊤ ∧ optimalCostToGo p c U s ≠ ⊥) ∧
    (∀ a ∈ U sbar, optimalCostQ p c U sbar a = 0) ∧
    undiscountedQMap sbar U hU p c (fun j ↦ optimalCostQ p c U j.1.1.1 j.1.1.2) =
      (fun j ↦ optimalCostQ p c U j.1.1.1 j.1.1.2) ∧
    ∀ y, undiscountedQMap sbar U hU p c y = y → y = fun j ↦ optimalCostQ p c U j.1.1.1 j.1.1.2 := by
  obtain ⟨V, hVfix, hVuniq, hV0, hV⟩ := optimalCostToGo_spec hp0 hp1 habs hc hU hsome himp
  obtain ⟨hQs, hQv, hQmin⟩ := optimalCostQ_eq hp0 hp1 habs hc hU hV0 hV
  have hmin := hQmin hVfix
  set g := minNonterminal sbar U hU with hg
  set xstar : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ :=
    fun j ↦ optimalCostQ p c U j.1.1.1 j.1.1.2 with hxstar
  -- the map at a vector whose summaries are `-W`
  have hFW : ∀ (y : {i : {p : S × A // p.2 ∈ U p.1} // i.1.1 ≠ sbar} → ℝ)
      (W : {s // s ≠ sbar} → ℝ), (∀ s : {s // s ≠ sbar}, g y s.1 = -W s) →
      ∀ j, undiscountedQMap sbar U hU p c y j =
        -qValue (reducedMDP p c sbar) 1 W ⟨j.1.1.1, j.2⟩ j.1.1.2 := by
    intro y W hW j
    have h0 : g y sbar = 0 := by simp [hg, minNonterminal]
    simp only [undiscountedQMap, qValue, reducedMDP, one_mul, ← hg]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ sbar, h0, mul_zero, zero_add]
    simp only [hW, mul_neg, Finset.sum_neg_distrib]
    ring
  have hgx : ∀ s : {s // s ≠ sbar}, g xstar s.1 = -V s := by
    intro s
    simp only [hg, minNonterminal, s.2, ↓reduceDIte, hxstar]
    rw [inf'_attach_eq (hU s.1) (fun a ↦ optimalCostQ p c U s.1 a)]
    exact hmin s
  have hFx : undiscountedQMap sbar U hU p c xstar = xstar := by
    funext j
    rw [hFW xstar V hgx j]
    have hq := hQv ⟨j.1.1.1, j.2⟩ j.1.1.2
    simp only at hq
    exact hq.symm
  refine ⟨fun s ↦ ?_, hQs, hFx, fun y hy ↦ ?_⟩
  · by_cases hs : s = sbar
    · subst hs
      rw [hV0]
      exact ⟨EReal.zero_ne_top, EReal.zero_ne_bot⟩
    · rw [hV ⟨s, hs⟩]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  -- a fixed point gives a solution of the Bellman equation, which is `V`
  set W : {s // s ≠ sbar} → ℝ := fun s ↦ -g y s.1 with hWdef
  have hgy : ∀ s : {s // s ≠ sbar}, g y s.1 = -W s := fun s ↦ by simp [hWdef]
  have hyv : ∀ j, y j = -qValue (reducedMDP p c sbar) 1 W ⟨j.1.1.1, j.2⟩ j.1.1.2 := fun j ↦ by
    rw [← hFW y W hgy j, hy]
  have hWfix : ∀ s, W s = (U s.1).sup' (hU s.1) (qValue (reducedMDP p c sbar) 1 W s) := by
    intro s
    have e : g y s.1 = (U s.1).inf' (hU s.1)
        (fun a ↦ -qValue (reducedMDP p c sbar) 1 W s a) := by
      simp only [hg, minNonterminal, s.2, ↓reduceDIte]
      rw [← inf'_attach_eq (hU s.1)]
      refine Finset.inf'_congr _ rfl fun a _ ↦ ?_
      exact hyv ⟨⟨(s.1, a.1), a.2⟩, s.2⟩
    simp only [hWdef, e]
    apply le_antisymm
    · exact neg_le.1 (Finset.le_inf' _ _ fun a ha ↦ neg_le_neg (Finset.le_sup' _ ha))
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (U s.1)
        (qValue (reducedMDP p c sbar) 1 W s) (hU s.1)
      refine (Finset.sup'_le _ _ hmax).trans (le_neg.1 ((Finset.inf'_le _ ha).trans ?_))
      exact le_rfl
  have hWV := hVuniq W hWfix
  funext j
  rw [hyv j, hWV]
  have hq := hQv ⟨j.1.1.1, j.2⟩ j.1.1.2
  simp only at hq
  exact hq.symm

end Cslib.MachineLearning.StochasticApproximation.QLearning
