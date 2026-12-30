/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Bioinformatics.Rearrangement.TranspositionBreakpoints
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases

/-! Tests for `Cslib.Bioinformatics.Rearrangement.TranspositionBreakpoints`. -/

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions
open Cslib.Bioinformatics.Rearrangement Cslib.Bioinformatics.Rearrangement.TranspositionBreakpoints

private theorem wellFormed_id : WellFormed ([0, 1, 2, 3], 0) :=
  ⟨by decide, by decide, rfl, rfl⟩

private theorem wellFormed_0213 : WellFormed ([0, 2, 1, 3], 0) :=
  ⟨by decide, by decide, rfl, rfl⟩

/-- The identity of `⟦0 ; 3⟧` has no breakpoints. -/
example : breakpointCount ⟨[0, 1, 2, 3], wellFormed_id⟩ = 0 := by decide

/-- `[0, 2, 1, 3]` has a breakpoint at each of its three position pairs. -/
example : breakpointCount ⟨[0, 2, 1, 3], wellFormed_0213⟩ = 3 := by decide

/-- Every position pair of the identity is an adjacency. -/
example (x : ℕ) (h1 : 1 ≤ x) (h3 : x ≤ 3) : IsAdjacency ⟨[0, 1, 2, 3], wellFormed_id⟩ x := by
  refine ⟨h1, by simpa using h3, ?_⟩
  interval_cases x <;> rfl

/-- The identity has no breakpoint. -/
example (x : ℕ) : ¬IsBreakpoint ⟨[0, 1, 2, 3], wellFormed_id⟩ x := by
  rintro ⟨h1, h3, hne⟩
  simp only [List.length_cons, List.length_nil] at h3
  interval_cases x <;> exact hne rfl

/-- In `[0, 2, 1, 3]`, the pair of positions `(0, 1)` is a breakpoint, since `2 ≠ 0 + 1`. -/
example : IsBreakpoint ⟨[0, 2, 1, 3], wellFormed_0213⟩ 1 :=
  ⟨le_rfl, by decide, by decide⟩

/-- Positions outside `1, …, n` are neither adjacencies nor breakpoints. -/
example : ¬IsAdjacency ⟨[0, 2, 1, 3], wellFormed_0213⟩ 0 ∧
    ¬IsBreakpoint ⟨[0, 2, 1, 3], wellFormed_0213⟩ 4 :=
  ⟨fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h.2.1 (by decide)⟩

/-- The directed gap count of a list of naturals sums, over its positions `k + 1`, the indicator
that the entry there is not one more than the entry before. -/
private theorem dirGapCount_map_eq_sum (l : List ℕ) :
    SortingByReversals.dirGapCount (l.map ((↑) : ℕ → ℤ)) =
      ∑ k ∈ Finset.range (l.length - 1), if l.getD (k + 1) 0 ≠ l.getD k 0 + 1 then 1 else 0 := by
  induction l with
  | nil => simp [SortingByReversals.dirGapCount]
  | cons a t ih =>
    cases t with
    | nil => simp [SortingByReversals.dirGapCount]
    | cons b t =>
      rw [List.map_cons, List.map_cons, SortingByReversals.dirGapCount, ← List.map_cons, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      simp only [List.getD_cons_zero, List.getD_cons_succ, zero_add]
      by_cases h : b = a + 1
      · simp [h]
      · have h' : (b : ℤ) - a ≠ 1 := by omega
        simp [h, h']

/-- The breakpoint count is the page's $d_b(\pi)$: the number of positions $x \in \{1, …, n\}$
with $\pi(x) \ne \pi(x - 1) + 1$. -/
private theorem breakpointCount_eq_card (π : {l : List ℕ // WellFormed (l, 0)}) :
    breakpointCount π = ((Finset.Icc 1 (π.1.length - 1)).filter fun x ↦
      π.1.getD x 0 ≠ π.1.getD (x - 1) 0 + 1).card := by
  rw [breakpointCount, dirGapCount_map_eq_sum, Finset.card_filter,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun k _ ↦ ?_
  simp [add_comm 1 k]

/-- The page's formula for `[0, 2, 1, 3]`, from `breakpointCount_eq_card`. -/
example : breakpointCount ⟨[0, 2, 1, 3], wellFormed_0213⟩ = ((Finset.Icc 1 3).filter fun x ↦
    [0, 2, 1, 3].getD x 0 ≠ [0, 2, 1, 3].getD (x - 1) 0 + 1).card :=
  breakpointCount_eq_card _
