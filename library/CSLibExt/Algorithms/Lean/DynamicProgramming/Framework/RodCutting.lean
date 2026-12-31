/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Basic
public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.BottomUp
public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Memoized
public import CSLibExt.Algorithms.Lean.DynamicProgramming.RodCutting

@[expose] public section

/-!
# Rod cutting as a dynamic-programming instance

Rod cutting (CLRS §14.1) as an instance of the dynamic-programming
framework over rod lengths. When addition preserves the order
(`IsOrderedAddMonoid α`), the framework instance reproduces the extended
bottom-up revenue table and its solution is the greatest composition revenue; every
revenue result below assumes this hypothesis. The cost results need no order
hypothesis: bottom-up evaluation from any initial table, and memoized evaluation of
the full rod from the empty cache, cost the same as the library's bottom-up
algorithm.
-/

namespace Cslib.Algorithms.Lean.RodCutting

universe u

variable {n : ℕ} {α : Type u}

/-- Rod cutting as a dynamic-programming problem over rod lengths:
subproblem `j` depends on every shorter length, the step maximizes
price-plus-remainder over the first cut, and the cost of `j` is the
number of first-cut candidates. -/
def dpProblem [AddCommMonoid α] [LinearOrder α] (prices : Vector α n) :
    DynamicProgramming.Problem (Fin (n + 1)) α where
  deps j := (List.finRange j.val).map fun i => ⟨j.val - (i.val + 1), by omega⟩
  wf := DynamicProgramming.Problem.wf_of_size Fin.val (by
    intro x y hy
    simp only [List.mem_map, List.mem_finRange] at hy
    obtain ⟨i, _, rfl⟩ := hy
    simp only []
    omega)
  step j vals :=
    if h : j = 0 then 0
    else
      Finset.univ.sup'
        ⟨⟨0, by
          have hv : j.val ≠ 0 := by simpa using h
          omega⟩, Finset.mem_univ _⟩
        fun i : Fin j.val =>
        prices[i.val]'(by omega) +
          vals ⟨j.val - (i.val + 1), by omega⟩ (by
            simp only [List.mem_map, List.mem_finRange]
            exact ⟨i, trivial, Fin.ext (by simp)⟩)
  cost j := j.val

/-- The extended bottom-up revenue table, indexed by rod length. -/
private abbrev table [AddCommMonoid α] [LinearOrder α] (prices : Vector α n) :
    Fin (n + 1) → α :=
  fun j => (extendedBottomUpCutRod prices).ret.1[j.val]

/-- If addition preserves the order (`IsOrderedAddMonoid α`), the table entry for the
empty rod is zero. -/
private theorem table_zero [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    (prices : Vector α n) : table prices 0 = 0 := by
  obtain ⟨c, hc⟩ := (extendedBottomUpCutRod_correct prices 0 (Nat.zero_le n)).1
  exact hc.symm.trans (compositionRevenue_zero prices c)

/-- If addition preserves the order (`IsOrderedAddMonoid α`), the table entry at length `j`
bounds every first-cut candidate `prices[i] + table (j - (i + 1))`. The proof builds a
composition attaining each candidate; the theorem itself states only the inequality. -/
private theorem candidate_le_table [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    (prices : Vector α n) (j : Fin (n + 1)) (i : Fin j.val) :
    prices[i.val]'(by omega) + table prices ⟨j.val - (i.val + 1), by omega⟩
      ≤ table prices j := by
  have hcast : (i.val + 1) + (j.val - (i.val + 1)) = j.val := by omega
  obtain ⟨c, hc⟩ :=
    (extendedBottomUpCutRod_correct prices (j.val - (i.val + 1)) (by omega)).1
  dsimp only at hc
  have hub := (extendedBottomUpCutRod_correct prices j.val (by omega)).2
  have hle := hub (Set.mem_range_self
    (((Composition.single (i.val + 1) (by omega)).append c).cast hcast))
  rw [compositionRevenue_cast, compositionRevenue_append, compositionRevenue_single,
    hc] at hle
  simpa only [table, Nat.add_sub_cancel] using hle

/-- If addition preserves the order (`IsOrderedAddMonoid α`), the framework instance
reproduces the extended bottom-up revenue table. -/
theorem dpProblem_solution [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (prices : Vector α n) (j : Fin (n + 1)) :
    (dpProblem prices).solution j
      = (extendedBottomUpCutRod prices).ret.1[j.val] := by
  refine (congrFun ((dpProblem prices).eq_solution (g := table prices) fun x => ?_) j).symm
  by_cases hx : x = 0
  · refine Eq.trans ?_ (dite_eq_left hx).symm
    exact hx ▸ table_zero prices
  · obtain ⟨i, -, hi, -⟩ := extendedBottomUpCutRod_firstCut prices x.val
      (Nat.pos_of_ne_zero (by simpa using hx)) (Fin.is_le x)
    refine Eq.trans ?_ (dite_eq_right hx).symm
    refine le_antisymm (hi.symm.trans_le ?_)
      (Finset.sup'_le _ _ fun i _ => candidate_le_table prices x i)
    exact Finset.le_sup' (fun i : Fin x.val => prices[i.val]'(by omega) +
      table prices ⟨x.val - (i.val + 1), by omega⟩) (Finset.mem_univ i)

/-- If addition preserves the order (`IsOrderedAddMonoid α`), the framework solution for rod
cutting is the greatest composition revenue. -/
theorem dpProblem_solution_isGreatest [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (prices : Vector α n) (j : Fin (n + 1)) :
    IsGreatest (Set.range fun parts : Composition j.val =>
        compositionRevenue prices parts (Fin.is_le j))
      ((dpProblem prices).solution j) := by
  rw [dpProblem_solution]
  exact extendedBottomUpCutRod_correct prices j.val (Fin.is_le j)

/-- If addition preserves the order (`IsOrderedAddMonoid α`), the instance returns the
bottom-up revenue at the full rod. -/
theorem dpProblem_solution_last [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] (prices : Vector α n) :
    (dpProblem prices).solution (Fin.last n) = (bottomUpCutRod prices).ret := by
  rw [dpProblem_solution]
  exact extendedBottomUpCutRod_revenue_eq prices

/-- From any initial table, bottom-up evaluation of the instance in increasing order of
length incurs the same candidate cost as the library's bottom-up algorithm. -/
theorem dpProblem_bottomUp_time [AddCommMonoid α] [LinearOrder α]
    [Inhabited α] (prices : Vector α n) (T : Fin (n + 1) → Option α) :
    ((dpProblem prices).bottomUp (List.finRange (n + 1)) T).time
      = (bottomUpCutRod prices).time := by
  rw [(dpProblem prices).bottomUp_time_univ (List.nodup_finRange (n + 1))
    (fun x => List.mem_finRange x) T]
  exact (Fin.sum_univ_eq_sum_range (fun i => i) (n + 1)).trans (bottomUpCutRod_time_sum prices).symm

/-- From the empty cache, evaluating the full rod incurs the same candidate cost as
`bottomUpCutRod`: every length is reachable from the full rod. -/
theorem dpProblem_memo_time [AddCommMonoid α] [LinearOrder α]
    [Inhabited α] (prices : Vector α n) :
    ((dpProblem prices).memo (Fin.last n) fun _ => none).time
      = (bottomUpCutRod prices).time := by
  have hreach : (dpProblem prices).reach (Fin.last n) = Finset.univ := by
    ext y
    simp only [DynamicProgramming.Problem.mem_reach, Finset.mem_univ, iff_true]
    rcases (Fin.le_last y).eq_or_lt with rfl | hy
    · exact .refl
    · have hyn : y.val < n := hy
      have hdep : y ∈ (dpProblem prices).deps (Fin.last n) := by
        simp only [dpProblem, List.mem_map]
        exact ⟨⟨n - (y.val + 1), by rw [Fin.val_last]; omega⟩, List.mem_finRange _,
          Fin.ext (by simp only [Fin.val_last]; omega)⟩
      exact .single hdep
  rw [(dpProblem prices).memo_time (Fin.last n), hreach]
  exact (Fin.sum_univ_eq_sum_range (fun i => i) (n + 1)).trans (bottomUpCutRod_time_sum prices).symm

end Cslib.Algorithms.Lean.RodCutting
