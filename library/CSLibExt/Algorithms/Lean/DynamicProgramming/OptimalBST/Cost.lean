/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Correctness
import all CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Internal.Construction
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal-BST candidate-event cost

Source: CLRS, fourth edition, Section 14.5, pages 400-407 and Figure 14.10.
Time counts the candidate evaluations performed by the same saved-table executor,
including each interval's first candidate. The exact count is `choose (n+2) 3`;
the bounds concern this selected event metric only. Full RAM, word, bit, allocator,
and space costs are excluded and remain separate source-resource obligations.
-/

set_option autoImplicit false
universe u
open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BinarySearchTree
open scoped BigOperators
namespace Cslib.Algorithms.Lean.OptimalBST
variable {R : Type u}

universe v w

private theorem fold_count {α : Type v} {β : Type w}
    (step : β → α → β) (count : β → Nat) (charge : α → Nat)
    (hStep : ∀ state item, count (step state item) = count state + charge item)
    (items : List α) (initial : β) :
    count (items.foldl step initial) = count initial + (items.map charge).sum := by
  have h := List.foldl_hom count (g₁ := step)
    (g₂ := fun saved item => saved + charge item) (l := items)
    (init := initial) (fun state item => (hStep state item).symm)
  rw [← h, ← List.foldl_map, List.sum_eq_foldl]
  simpa only [Nat.add_zero] using
    (List.foldl_assoc (op := fun a b : Nat => a + b) (l := items.map charge)
      (a₁ := count initial) (a₂ := 0))

private theorem execute_count_sum [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : Nat} (p : Vector R n)
    (q : Vector R (n + 1)) :
    (execute p q).2.2.2 =
      ((List.range' 0 n).attach.map (fun i => (i.val + 1) * (n - i.val))).sum := by
  simp only [execute, Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, yield_if,
    List.forIn'_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  -- The pass at offset `i` handles `n - i` intervals of length `i + 1`.
  refine (fold_count (β := _ × _ × _ × Nat) _ (fun state => state.2.2.2)
    (fun i => (i.val + 1) * (n - i.val)) ?_ _ _).trans (Nat.zero_add _)
  intro state lengthOffset
  have hLength := List.mem_range'.mp lengthOffset.property
  refine (fold_count (β := _ × _ × _ × Nat) _ (fun state => state.2.2.2)
    (fun _ => lengthOffset.val + 1) ?_ _ _).trans ?_
  · intro state a
    have hStart := List.mem_range'.mp a.property
    have hWrite := interval_write p q state.1 state.2.1 state.2.2.1
      a.val (lengthOffset.val + 1) (by omega) (by omega) state.2.2.2
    simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, yield_if,
      List.forIn'_pure_yield_eq_foldl, pure_bind, Id.run_pure] at hWrite
    exact congrArg (fun state => state.2.2.2) hWrite
  · have hStarts : n - (lengthOffset.val + 1) + 1 = n - lengthOffset.val := by omega
    simp [hStarts, Nat.mul_comm]

private theorem offset_sum_choose_two (n : Nat) :
    ((List.range n).map (fun k => k + 1)).sum = (n + 1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.sum_range_succ, ih, Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
    exact Nat.add_comm _ _

private theorem candidate_sum_choose_three (n : Nat) :
    ((List.range n).map (fun k => (k + 1) * (n - k))).sum = (n + 2).choose 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.sum_range_succ]
    have hMap : (List.range n).map (fun k => (k + 1) * (n + 1 - k)) =
        (List.range n).map (fun k => (k + 1) * (n - k) + (k + 1)) := by
      apply List.map_congr_left
      intro k hk
      have hkN : k < n := List.mem_range.mp hk
      rw [show n + 1 - k = n - k + 1 from by omega, Nat.mul_add, Nat.mul_one]
    rw [hMap, List.sum_map_add, ih, offset_sum_choose_two]
    simp only [Nat.add_sub_cancel_left, Nat.mul_one]
    have hTwo : (n + 1).choose 2 + (n + 1) = (n + 2).choose 2 := by
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
      exact Nat.add_comm _ _
    rw [Nat.add_assoc, hTwo, Nat.choose_succ_succ' (n + 2) 2]
    exact Nat.add_comm _ _

private theorem execute_count_choose [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : Nat} (p : Vector R n)
    (q : Vector R (n + 1)) :
    (execute p q).2.2.2 = (n + 2).choose 3 := by
  rw [execute_count_sum]
  have hMap : (List.range' 0 n).attach.map
      (fun i => (i.val + 1) * (n - i.val)) =
      (List.range n).map (fun k => (k + 1) * (n - k)) := by
    rw [show (fun i : {i // i ∈ List.range' 0 n} => (i.val + 1) * (n - i.val)) =
      (fun k => (k + 1) * (n - k)) ∘ Subtype.val from rfl]
    rw [← List.map_map, List.attach_map_subtype_val, ← List.range_eq_range']
  rw [hMap]
  exact candidate_sum_choose_three n


/-- **Exact running time of the optimal BST procedure.** Let $R$ be a linearly ordered additive
commutative monoid in which addition is monotone. For every natural number $n$ and all
$p_0, \dots, p_{n-1}, q_0, \dots, q_n \in R$, the running time of the optimal binary search tree
procedure on these weights, which is the number of candidate roots it examines, equals
$\binom{n+2}{3}$. -/
public theorem optimalBST_time [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] :
    ∀ (n : Nat) (p : Vector R n) (q : Vector R (n + 1)),
      (optimalBST p q).time = Nat.choose (n + 2) 3 := by
  intro n p q
  exact execute_count_choose p q

private theorem six_mul_choose_three (n : Nat) :
    6 * Nat.choose (n + 2) 3 = n * (n + 1) * (n + 2) := by
  calc
    6 * Nat.choose (n + 2) 3 = (n + 2).descFactorial 3 := by
      simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3).symm
    _ = n * (n + 1) * (n + 2) := by
      simp [Nat.descFactorial, show n + 2 - 1 = n + 1 by omega, Nat.mul_assoc]

/-- **Cubic running time of the optimal BST procedure.** Let $R$ be a linearly ordered additive
commutative monoid in which addition is monotone. For every natural number $n$ and all
$p_0, \dots, p_{n-1}, q_0, \dots, q_n \in R$, the running time $T$ of the optimal binary search
tree procedure on these weights, which is the number of candidate roots it examines, satisfies
$n^3 \le 6T$ and $T \le n^3$. -/
public theorem optimalBST_time_bounds [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] :
    ∀ (n : Nat) (p : Vector R n) (q : Vector R (n + 1)),
      n ^ 3 ≤ 6 * (optimalBST p q).time ∧ (optimalBST p q).time ≤ n ^ 3 := by
  intro n p q
  rw [optimalBST_time]
  constructor
  · rw [six_mul_choose_three]
    nlinarith [Nat.zero_le n]
  · have identity := six_mul_choose_three n
    by_cases small : n = 0
    · subst n
      decide
    · have positive : 0 < n := Nat.pos_of_ne_zero small
      have first : n + 1 ≤ 2 * n := by omega
      have second : n + 2 ≤ 3 * n := by omega
      have productBound : n * (n + 1) * (n + 2) ≤ 6 * n ^ 3 := by
        calc
          _ ≤ n * (2 * n) * (3 * n) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left n first) second
          _ = 6 * n ^ 3 := by ring
      nlinarith [productBound]

end Cslib.Algorithms.Lean.OptimalBST
