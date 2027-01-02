/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic

/-!
# A queue with batch arrivals

A step removes the head before appending a batch. This is the queue convention for
breadth-first forest exploration, where a batch lists the children of the removed vertex.

The queue results are derived here. For the running-total identity only, see the Mathlib
Community, *Mathlib* v4.36.0, `Finset.sum_range_induction`, the additive form of
[`Finset.prod_range_induction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L646-L658).
-/

namespace BatchQueue

variable {α : Type*}

/-- Starting with queue `q`, remove one head before appending each successive batch in order.
Return the removed entries in removal order and the final queue. If a step starts with an
empty queue, fail without appending its batch. No batches means success with queue `q`. -/
@[expose] public def run : List α → List (List α) → Option (List α × List α)
  | q, [] => some ([], q)
  | [], _ :: _ => none
  | x :: q, b :: bs => (run (q ++ b) bs).map fun (removed, left) => (x :: removed, left)

/-- The initial length of `q` plus the sum of the batch lengths minus one per batch in
`bs.take j`, computed in the integers whether or not the prefix succeeds. -/
@[expose] public def total (q : List α) (bs : List (List α)) (j : ℕ) : ℤ :=
  q.length + ((bs.take j).map fun b => (b.length : ℤ) - 1).sum

private theorem total_cons (x : α) (q b : List α) (bs : List (List α)) (j : ℕ) :
    total (x :: q) (b :: bs) (j + 1) = total (q ++ b) bs j := by
  simp only [total, List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
    List.length_append]
  omega

private theorem isSome_take (q : List α) (bs : List (List α)) (j : ℕ) (hj : j ≤ bs.length) :
    (run q (bs.take j)).isSome ↔ ∀ h < j, 0 < total q bs h := by
  induction j generalizing q bs with
  | zero => simp [run]
  | succ j ih =>
    rw [Nat.forall_lt_succ_left]
    cases bs with
    | nil => simp at hj
    | cons b bs =>
      cases q with
      | nil => simp [run, total]
      | cons x q =>
        have start : 0 < total (x :: q) (b :: bs) 0 := by simp [total]
        simp only [List.take_succ_cons, run, Option.isSome_map, start, true_and, total_cons]
        exact ih (q ++ b) bs (Nat.le_of_succ_le_succ hj)

/-- **Queue conservation along successful removals.** The empty prefix removes nothing and
leaves `q` with its original length. For every `j ≤ bs.length`, if the first `j` batches
succeed, the removed entries followed by the remaining queue equal `q` followed by those
batches in order, including repetitions. The remaining length is the integer total at `j`. -/
public theorem run_conservation (q : List α) (bs : List (List α)) :
    run q (bs.take 0) = some ([], q) ∧ total q bs 0 = q.length ∧
    ∀ j ≤ bs.length, ∀ removed left : List α,
      run q (bs.take j) = some (removed, left) →
      removed ++ left = q ++ (bs.take j).flatten ∧ (left.length : ℤ) = total q bs j := by
  refine ⟨by simp [run], by simp [total], ?_⟩
  intro j hj
  induction j generalizing q bs with
  | zero => simp [run, total]
  | succ j ih =>
    cases bs with
    | nil => simp at hj
    | cons b bs =>
      cases q with
      | nil => simp [run]
      | cons x q =>
        intro removed left h
        rw [List.take_succ_cons, run, Option.map_eq_some_iff] at h
        obtain ⟨⟨xs, ys⟩, hs, he⟩ := h
        change (x :: xs, ys) = (removed, left) at he
        cases he
        obtain ⟨hlist, hlen⟩ := ih (q ++ b) bs (Nat.le_of_succ_le_succ hj) _ _ hs
        simp [hlist, hlen, total_cons]

/-- **First empty time of a queue with finite batches.** For `j ≤ bs.length` the first `j`
removals succeed exactly when the integer totals are positive at all times strictly before `j`.
The queue first empties at `j` (a successful run with empty residual queue) exactly when
these inequalities hold and the total at `j` is zero. Such a time need not exist.
The prefix of length zero always succeeds and ends empty exactly when `q` has length zero. -/
public theorem run_iff_prefix_totals_pos (q : List α) (bs : List (List α)) :
    (∀ j ≤ bs.length,
      ((run q (bs.take j)).isSome ↔ ∀ h < j, 0 < total q bs h) ∧
      ((∃ removed, run q (bs.take j) = some (removed, [])) ↔
        (∀ h < j, 0 < total q bs h) ∧ total q bs j = 0)) ∧
    (run q (bs.take 0)).isSome ∧
    ((∃ removed, run q (bs.take 0) = some (removed, [])) ↔ q.length = 0) := by
  refine ⟨?_, by simp [run], by simp [run]⟩
  intro j hj
  have success := isSome_take q bs j hj
  have conserve := (run_conservation q bs).2.2 j hj
  refine ⟨success, ?_⟩
  rw [← success]
  constructor
  · rintro ⟨removed, h⟩
    exact ⟨by simp [h], (conserve removed [] h).2.symm⟩
  · rintro ⟨h, hz⟩
    obtain ⟨⟨removed, left⟩, hr⟩ := Option.isSome_iff_exists.mp h
    have hempty : left = [] := by simpa using (conserve removed left hr).2.trans hz
    exact ⟨removed, hempty ▸ hr⟩

end BatchQueue
