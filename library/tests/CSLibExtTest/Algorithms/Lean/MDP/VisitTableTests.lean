/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.VisitTable

/-!
# Tests for the outcomes of an MDP from an independent table

A rule chooses each action from a seed and the history; a table holds, for every pair of a state
and an action, a row of entries, each a reward in $[0, 1]$ and a next state.

* With one state and one action, for every rule, seed and table, the outcomes observed in the two
  steps of the run on the table are the first two entries of the row of the only pair.
* For types of states and actions with decidable equality, every rule, seed, table, start state,
  number $t$ of steps and pair, the sum of the rewards at the pair in the first $t$ steps is the
  sum of the rewards of the first $N$ entries of its row, $N$ the number of visits of the pair.
* For a measurable space of states, outcome laws $\nu(s, a)$ that are probability measures, a pair
  $(s, a)$ and $n$, under the product law of the table the first $n$ entries of the row of
  $(s, a)$ are independent and each has the law $\nu(s, a)$.

The third example assumes outcome laws that are probability measures; every other hypothesis is
proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.VisitTable

open MeasureTheory ProbabilityTheory Finset Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.VisitTable
open scoped unitInterval

/-- With one state and one action, for every rule, seed and table, the outcomes observed in the
first two steps of the run are the first two entries of the row of the only pair. -/
example {U : Type} (act : (t : ℕ) → U → History (Fin 1) (Fin 1 × ℝ) t → Fin 1) (u : U)
    (ω : Table (Fin 1) (Fin 1)) :
    observedOutcomes 2 (tableRun act u ω 0 2) 0 0 =
      [(((ω ((0, 0), 0)).1 : ℝ), (ω ((0, 0), 0)).2),
        (((ω ((0, 0), 1)).1 : ℝ), (ω ((0, 0), 1)).2)] := by
  rw [observedOutcomes_tableRun]
  have h0 : ∀ t h, act t u h = 0 := fun _ _ ↦ Subsingleton.elim _ _
  have hv : UCRL2.visitCount 2 (tableRun act u ω 0 2) 0 0 = 2 := by
    simp [UCRL2.visitCount, tableRun, History.last, Subsingleton.elim _ (0 : Fin 1)]
  rw [hv]
  rfl

/-- For state and action types with decidable equality, every rule, seed, table, start state, $t$
and pair, the reward sum at the pair in the first $t$ steps is the sum of the rewards of the first
$N$ entries of its row, where $N$ is its visit count. -/
example {S A U : Type} [DecidableEq S] [DecidableEq A]
    (act : (t : ℕ) → U → History S (A × ℝ) t → A) (u : U) (ω : Table S A) (s₁ : S) (t : ℕ)
    (s : S) (a : A) :
    UCRL2.rewardSum t (tableRun act u ω s₁ t) s a =
      ∑ k ∈ range (UCRL2.visitCount t (tableRun act u ω s₁ t) s a), ((ω ((s, a), k)).1 : ℝ) :=
  rewardSum_tableRun act u ω s₁ t s a

/-- For a measurable state space and probability outcome laws $\nu(s,a)$ on $[0,1]\times S$, under
the law of the table the first $n$ entries of the row of $(s,a)$ are independent, and every entry of
that row has law $\nu(s,a)$. -/
example {S A : Type} [MeasurableSpace S] (ν : S → A → Measure (I × S))
    [∀ s a, IsProbabilityMeasure (ν s a)] (s : S) (a : A) (n : ℕ) :
    iIndepFun (fun (k : Fin n) (ω : Table S A) ↦ ω ((s, a), (k : ℕ))) (tableLaw ν) ∧
      ∀ k : ℕ, HasLaw (fun ω : Table S A ↦ ω ((s, a), k)) (ν s a) (tableLaw ν) :=
  ⟨iIndepFun_row ν s a n, fun k ↦ hasLaw_tableEntry ν ((s, a), k)⟩

end CSLibExtTest.Algorithms.Lean.MDP.VisitTable
