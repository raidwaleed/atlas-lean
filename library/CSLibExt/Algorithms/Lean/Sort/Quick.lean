/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.Partition
import Mathlib.Data.Nat.Choose.Basic

/-!
# Deterministic list quicksort

This module adapts quicksort from Cormen, Leiserson, Rivest, and Stein,
*Introduction to Algorithms*, 4th ed., Section 7.1, to immutable lists. The first element
is the deterministic pivot, and `partition3` groups duplicate pivots in one recursive step.

Each element comparison costs one tick; dispatch, list construction, and recursion are free.
The proved bound is worst-case; there is no randomized or expected-time claim.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM

universe u

variable {α : Type u} [LinearOrder α]

/-- **Quicksort.** Deterministic quicksort on lists over a linear order, using the first entry as
pivot and counting comparisons. The empty list is returned unchanged at no cost. On a list with
first entry $p$ and tail $t$, the algorithm stably splits $t$ into the entries less than $p$, equal
to $p$ and greater than $p$, using one comparison per entry of $t$; it then recursively sorts the
lesser and greater parts and returns the sorted lesser part, followed by $p$, the entries equal to
$p$ in their original order, and the sorted greater part. The cost is the total number of
comparisons. -/
def quickSort (xs : List α) : TimeM Nat (List α) :=
  let rec loop : Nat → List α → TimeM Nat (List α)
    | 0, _ => pure []
    | _ + 1, [] => pure []
    | fuel + 1, pivot :: tail => do
        let parts ← partition3 pivot tail
        let below ← loop fuel parts.below
        let above ← loop fuel parts.above
        return below ++ (pivot :: (parts.equal ++ above))
  loop xs.length xs

private theorem pairwise_partition_append (pivot : α)
    {below equal above : List α}
    (hbelowSorted : List.Pairwise (fun x y => x ≤ y) below)
    (haboveSorted : List.Pairwise (fun x y => x ≤ y) above)
    (hbelow : ∀ x ∈ below, x < pivot)
    (hequal : ∀ x ∈ equal, x = pivot)
    (habove : ∀ x ∈ above, pivot < x) :
    List.Pairwise (fun x y => x ≤ y) (below ++ (pivot :: (equal ++ above))) := by
  have hpivot : ∀ x ∈ pivot :: (equal ++ above), pivot ≤ x := by
    simp only [List.mem_cons, List.mem_append]
    rintro x (rfl | hx | hx)
    exacts [le_rfl, (hequal x hx).ge, (habove x hx).le]
  have hequalSorted : List.Pairwise (fun x y : α => x ≤ y) equal :=
    List.pairwise_of_forall_mem_list fun x hx y hy => by rw [hequal x hx, hequal y hy]
  exact List.pairwise_append.2 ⟨hbelowSorted, List.pairwise_cons.2
    ⟨fun x hx => hpivot x (.tail _ hx), List.pairwise_append.2 ⟨hequalSorted, haboveSorted,
      fun x hx y hy => (hequal x hx).trans_le (habove y hy).le⟩⟩,
    fun x hx y hy => (hbelow x hx).le.trans (hpivot y hy)⟩

/-- **Correctness of quicksort.** For every list $\ell$ over a linear order, the output of
quicksort on $\ell$ is sorted in nondecreasing order and is a permutation of $\ell$; in
particular every value occurs in the output exactly as often as in $\ell$. -/
theorem quickSort_correct (xs : List α) :
    List.Pairwise (fun x y => x ≤ y) (quickSort xs).ret ∧
      List.Perm (quickSort xs).ret xs := by
  have loop_correct (fuel : Nat) (ys : List α) (hlen : ys.length ≤ fuel) :
      List.Pairwise (fun x y => x ≤ y) (quickSort.loop fuel ys).ret ∧
        List.Perm (quickSort.loop fuel ys).ret ys := by
    induction fuel generalizing ys with
    | zero => simp_all [quickSort.loop]
    | succ fuel ih =>
      cases ys with
      | nil => simp [quickSort.loop]
      | cons pivot tail =>
        obtain ⟨hpartsPerm, hbelow, hequal, habove⟩ := partition3_correct pivot tail
        have hpartsLength := partition3_length pivot tail
        rw [List.length_cons] at hlen
        obtain ⟨hbelowSorted, hbelowPerm⟩ := ih (partition3 pivot tail).ret.below (by omega)
        obtain ⟨haboveSorted, habovePerm⟩ := ih (partition3 pivot tail).ret.above (by omega)
        simp only [quickSort.loop, ret_bind, ret_pure]
        rw [List.append_assoc] at hpartsPerm
        exact ⟨pairwise_partition_append pivot hbelowSorted haboveSorted
            (fun x hx => hbelow x (hbelowPerm.mem_iff.mp hx)) hequal
            fun x hx => habove x (habovePerm.mem_iff.mp hx),
          (hbelowPerm.append ((habovePerm.append_left _).cons pivot)).trans
            (List.perm_middle.trans (hpartsPerm.cons pivot))⟩
  exact loop_correct xs.length xs le_rfl

private theorem recursive_cost_le_choose (a b n : Nat) (h : a + b ≤ n) :
    a.choose 2 + b.choose 2 + n ≤ (n + 1).choose 2 := by
  have hsucc (m : Nat) : (m + 1).choose 2 = m + m.choose 2 := by
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
  have hadd (m : Nat) : m.choose 2 + b.choose 2 ≤ (m + b).choose 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_right_comm, hsucc, hsucc]
      omega
  have hmono : (a + b).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 h
  have habsum := hadd a
  rw [hsucc]
  omega

/-- **Worst-case comparison bound for quicksort.** For every list of length $n$ over a linear
order, quicksort performs at most $n(n-1)/2$ comparisons. -/
theorem quickSort_time (xs : List α) :
    (quickSort xs).time ≤ xs.length * (xs.length - 1) / 2 := by
  have loop_time (fuel : Nat) (ys : List α) (hlen : ys.length ≤ fuel) :
      (quickSort.loop fuel ys).time ≤ ys.length.choose 2 := by
    induction fuel generalizing ys with
    | zero => simp [quickSort.loop]
    | succ fuel ih =>
      cases ys with
      | nil => simp [quickSort.loop]
      | cons pivot tail =>
        have hpartsLength := partition3_length pivot tail
        rw [List.length_cons] at hlen
        have hbelowTime := ih (partition3 pivot tail).ret.below (by omega)
        have haboveTime := ih (partition3 pivot tail).ret.above (by omega)
        have hrecursive := recursive_cost_le_choose (partition3 pivot tail).ret.below.length
          (partition3 pivot tail).ret.above.length tail.length (by omega)
        simp only [quickSort.loop, time_bind, time_pure, partition3_time, List.length_cons]
        omega
  rw [← Nat.choose_two_right]
  exact loop_time xs.length xs le_rfl

end Cslib.Algorithms.Lean.TimeM
