/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.UCRL2ConfidenceSets
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.UnitInterval

/-!
# Outcomes of an MDP from an independent table

In a finite MDP in which the action $a$ in the state $s$ yields a reward in $[0, 1]$ and a next
state with joint law $\nu(s, a)$, the outcomes can be drawn beforehand: a table holds, for every
pair $(s, a)$, the outcomes $(R_i^{s,a}, X_i^{s,a})$, $i \ge 0$, of its successive visits, all
independent with laws $\nu(s, a)$. A rule that chooses each action from a seed $u$ and the history
then runs on the table, reading at each step the next unused entry of the row of the current pair.
The outcomes observed at a pair are the first entries of its row, so the statistics of a pair are
those of the first $N$ entries of its row, whatever the rule.

* `Table`, `tableRun`, `tableLaw`: the table, the run of a rule on it and its law.
* `observedOutcomes_tableRun`, `rewardSum_tableRun`, `transitionCount_tableRun`: the observed
  outcomes and the statistics of a pair come from the first entries of its row.
* `hasLaw_tableEntry`, `iIndepFun_row`: the entries of a row have the law $\nu(s, a)$ and are
  independent.

The number $N$ of visits is random and depends on the entries, so given $N = n$ the first $n$
entries need not be independent with law $\nu(s, a)$, and bounds on them take a union over the
values of $N$. The run needs no measurability of the rule.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Section
  4.6.
* T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*, Journal
  of Machine Learning Research 11 (2010), 1563–1600, Appendix C.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval

namespace Cslib.Algorithms.Lean.MarkovDecision.VisitTable

open UCRL2 (visitCount rewardSum transitionCount)

universe u v

variable {S A : Type u} [DecidableEq S] [DecidableEq A]

/-- **Table of outcomes.** For states $S$ and actions $A$, an entry $(R_i^{s,a}, X_i^{s,a})$ of a
reward in $[0, 1]$ and a next state for every pair $(s, a)$ and every $i \ge 0$; the row of $(s, a)$
holds the outcomes of its successive visits.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
Section 4.6, the stack model of rewards, in substance; T. Jaksch, R. Ortner and P. Auer,
*Near-optimal regret bounds for reinforcement learning*, Journal of Machine Learning Research 11
(2010), 1563–1600, Appendix C.1, in substance. -/
abbrev Table (S A : Type u) : Type u := (S × A) × ℕ → I × S

/-- **Run of an algorithm on a table.** For state and action types with decidable equality, a rule
that chooses each action from a seed $u$ and the history, a table $\omega$ and a start state $s_1$:
the history of the first $t$ steps, in which step $t$ at the pair $(s_t,a_t)$, visited $N$ times
before, has the reward and next state of entry $N$ of the row of $(s_t,a_t)$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
Section 4.6, in substance. -/
def tableRun {U : Type v} (act : (t : ℕ) → U → History S (A × ℝ) t → A) (u : U)
    (ω : Table S A) (s₁ : S) : (t : ℕ) → History S (A × ℝ) t
  | 0 => s₁
  | t + 1 =>
    (tableRun act u ω s₁ t, (act t u (tableRun act u ω s₁ t),
      ((ω ((History.last t (tableRun act u ω s₁ t), act t u (tableRun act u ω s₁ t)),
        visitCount t (tableRun act u ω s₁ t) (History.last t (tableRun act u ω s₁ t))
          (act t u (tableRun act u ω s₁ t)))).1 : ℝ)),
      (ω ((History.last t (tableRun act u ω s₁ t), act t u (tableRun act u ω s₁ t)),
        visitCount t (tableRun act u ω s₁ t) (History.last t (tableRun act u ω s₁ t))
          (act t u (tableRun act u ω s₁ t)))).2)

/-- **Outcomes observed at a pair.** For state and action types with decidable equality, the list,
in order, of the rewards and next states of the steps of a history at the pair $(s,a)$.

Source: introduced here as notation. -/
def observedOutcomes : (t : ℕ) → History S (A × ℝ) t → S → A → List (ℝ × S)
  | 0, _, _, _ => []
  | t + 1, h, s, a => observedOutcomes t h.1 s a ++
      if History.last t h.1 = s ∧ h.2.1.1 = a then [(h.2.1.2, h.2.2)] else []

/-- **The outcomes observed at a pair are the first entries of its row. For sets $S$ of states and
$A$ of actions with decidable equality, a rule that chooses each action from a seed $u$ and the
history, a seed, a table $\omega$, a start state and every $t$, the list of the rewards and next
states observed at a pair $(s, a)$ in the first $t$ steps of the run on the table is, in order, the
list of the first $N$ entries of the row of $(s, a)$, where $N$ is the number of visits of $(s, a)$
in these steps.**

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
Section 4.6, in substance; derived here. -/
theorem observedOutcomes_tableRun {U : Type v} (act : (t : ℕ) → U → History S (A × ℝ) t → A)
    (u : U) (ω : Table S A) (s₁ : S) (t : ℕ) (s : S) (a : A) :
    observedOutcomes t (tableRun act u ω s₁ t) s a =
      (List.range (visitCount t (tableRun act u ω s₁ t) s a)).map
        fun k ↦ (((ω ((s, a), k)).1 : ℝ), (ω ((s, a), k)).2) := by
  induction t with
  | zero => simp [observedOutcomes, visitCount]
  | succ t ih =>
    simp only [observedOutcomes, visitCount, tableRun]
    rw [ih]
    by_cases hc : History.last t (tableRun act u ω s₁ t) = s ∧ act t u (tableRun act u ω s₁ t) = a
    · simp only [hc.1, hc.2, and_self, ite_true, List.range_succ, List.map_append, List.map_cons,
        List.map_nil]
    · simp only [hc, ite_false, List.append_nil, add_zero]

/-- **For sets of states and actions with decidable equality, every $t$, every history of $t$
steps and every pair $(s, a)$, the sum of the rewards of the steps at $(s, a)$ is the sum of the
rewards in the list of the outcomes observed at $(s, a)$.**

Source: derived here. -/
theorem rewardSum_eq_sum_observedOutcomes : (t : ℕ) → (h : History S (A × ℝ) t) →
    (s : S) → (a : A) → rewardSum t h s a = ((observedOutcomes t h s a).map Prod.fst).sum
  | 0, _, _, _ => by simp [rewardSum, observedOutcomes]
  | t + 1, h, s, a => by
    simp only [rewardSum, observedOutcomes, List.map_append, List.sum_append,
      rewardSum_eq_sum_observedOutcomes t h.1 s a]
    split_ifs <;> simp

/-- **For sets of states and actions with decidable equality, every $t$, every history of $t$
steps, every pair $(s, a)$ and every state $s'$, the number of steps at $(s, a)$ followed by $s'$
is the number of outcomes observed at $(s, a)$ with next state $s'$.**

Source: derived here. -/
theorem transitionCount_eq_count : (t : ℕ) → (h : History S (A × ℝ) t) → (s : S) → (a : A) →
    (s' : S) → transitionCount t h s a s' = ((observedOutcomes t h s a).map Prod.snd).count s'
  | 0, _, _, _, _ => by simp [transitionCount, observedOutcomes]
  | t + 1, h, s, a, s' => by
    simp only [transitionCount, observedOutcomes, List.map_append, List.count_append,
      transitionCount_eq_count t h.1 s a s']
    by_cases hc : History.last t h.1 = s ∧ h.2.1.1 = a
    · by_cases hy : h.2.2 = s'
      · simp [hc, hy]
      · simp [hc, hy]
    · have hc' : ¬(History.last t h.1 = s ∧ h.2.1.1 = a ∧ h.2.2 = s') :=
        fun h' ↦ hc ⟨h'.1, h'.2.1⟩
      simp [hc, hc']

-- a sum over the list of the first `n` numbers is a sum over `range n`
private theorem sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

-- a count over the list of the first `n` numbers is a count over `range n`
private theorem count_map_range (n : ℕ) (g : ℕ → S) (y : S) :
    ((List.range n).map g).count y = #{k ∈ range n | g k = y} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, range_add_one, filter_insert]
    by_cases hy : g n = y
    · simp only [hy, ite_true]
      rw [card_insert_of_notMem (by simp)]
      simp [← hy]
    · simp [hy]

/-- **On the table, the reward sum of a pair after $t$ steps is the sum of the rewards of the first
$N$ entries of its row: for sets $S$ of states and $A$ of actions with decidable equality, a rule
that chooses each action from a seed $u$ and the history, a seed, a table $\omega$, a start state
and every $t$, the sum of the rewards of the steps at a pair $(s, a)$ in the first $t$ steps of the
run on the table is the sum of the rewards of the first $N$ entries of the row of $(s, a)$, where
$N$ is the number of visits of $(s, a)$ in these steps.**

Source: derived here. -/
theorem rewardSum_tableRun {U : Type v} (act : (t : ℕ) → U → History S (A × ℝ) t → A) (u : U)
    (ω : Table S A) (s₁ : S) (t : ℕ) (s : S) (a : A) :
    rewardSum t (tableRun act u ω s₁ t) s a =
      ∑ k ∈ range (visitCount t (tableRun act u ω s₁ t) s a), ((ω ((s, a), k)).1 : ℝ) := by
  rw [rewardSum_eq_sum_observedOutcomes, observedOutcomes_tableRun, List.map_map]
  exact sum_map_range _ _

/-- **On the table, the number of transitions from a pair to $s'$ after $t$ steps is the number of
the first $N$ entries of its row with next state $s'$: for sets $S$ of states and $A$ of actions
with decidable equality, a rule that chooses each action from a seed $u$ and the history, a seed, a
table $\omega$, a start state and every $t$, for every pair $(s, a)$ and every state $s'$, the
number of steps at $(s, a)$ followed by $s'$ in the first $t$ steps of the run on the table is the
number of the first $N$ entries of the row of $(s, a)$ with next state $s'$, where $N$ is the number
of visits of $(s, a)$ in these steps.**

Source: derived here. -/
theorem transitionCount_tableRun {U : Type v} (act : (t : ℕ) → U → History S (A × ℝ) t → A)
    (u : U) (ω : Table S A) (s₁ : S) (t : ℕ) (s : S) (a : A) (s' : S) :
    transitionCount t (tableRun act u ω s₁ t) s a s' =
      #{k ∈ range (visitCount t (tableRun act u ω s₁ t) s a) | (ω ((s, a), k)).2 = s'} := by
  rw [transitionCount_eq_count, observedOutcomes_tableRun, List.map_map]
  exact count_map_range _ _ _

section Law

variable [MeasurableSpace S] (ν : S → A → Measure (I × S)) [∀ s a, IsProbabilityMeasure (ν s a)]

/-- **Law of the table.** For a measurable state space and probability outcome laws $\nu(s,a)$ on
$[0,1]\times S$, the product law under which all entries are independent and the entries of the row
of $(s,a)$ have law $\nu(s,a)$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
Section 4.6, in substance. -/
noncomputable def tableLaw : Measure (Table S A) :=
  Measure.infinitePi fun i : (S × A) × ℕ ↦ ν i.1.1 i.1.2

/-- **For a measurable space of states and outcome laws $\nu(s, a)$ on $[0, 1] \times S$ that are
probability measures, the law of the table is a probability measure.**

Source: derived here. -/
instance isProbabilityMeasure_tableLaw : IsProbabilityMeasure (tableLaw ν) := by
  unfold tableLaw
  infer_instance

omit [DecidableEq S] [DecidableEq A] in
/-- **For a measurable space of states and outcome laws $\nu(s, a)$ on $[0, 1] \times S$ that are
probability measures, every entry of the row of every pair $(s, a)$ has the law $\nu(s, a)$ under
the law of the table.**

Source: derived here. -/
theorem hasLaw_tableEntry (i : (S × A) × ℕ) :
    HasLaw (fun ω : Table S A ↦ ω i) (ν i.1.1 i.1.2) (tableLaw ν) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

omit [DecidableEq S] [DecidableEq A] in
/-- **For a measurable space of states, outcome laws $\nu(s, a)$ on $[0, 1] \times S$ that are
probability measures, every pair $(s, a)$ and every $n$, the first $n$ entries of the row of
$(s, a)$ are independent under the law of the table.**

Source: derived here. -/
theorem iIndepFun_row (s : S) (a : A) (n : ℕ) :
    iIndepFun (fun (k : Fin n) (ω : Table S A) ↦ ω ((s, a), (k : ℕ))) (tableLaw ν) := by
  have h := iIndepFun_infinitePi (P := fun i : (S × A) × ℕ ↦ ν i.1.1 i.1.2)
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  exact h.precomp (g := fun k : Fin n ↦ ((s, a), (k : ℕ)))
    fun k l hkl ↦ Fin.ext (congrArg Prod.snd hkl)

end Law

end Cslib.Algorithms.Lean.MarkovDecision.VisitTable
