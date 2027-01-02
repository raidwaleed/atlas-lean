/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.PowerBlock

/-!
# Tests for integer powers and squares in a sequence

* The sequence `0, 0, 2, 3, 4, …` (that is, `n ↦ if n < 2 then 0 else n`) has a square at
  `(0, 1)`.
* The sequence `n ↦ n % 2` has a `3`-power at `(0, 2)`: the block `0 1 0 1 0 1`.
* For `n ↦ n % 2`, the length-`6` factor at `0` is three copies of the length-`2` factor at `0`
  (`isPowerAt_iff_factorList`).
* A `3`-power at some `(i, m)` gives a nonempty word whose cube is a nonempty factor
  (`exists_isPowerAt_iff`).
* A square-free sequence has no square at `(i, m)` for any `i`, `m`
  (`isInfiniteSquareFreeWord_iff_forall_not_isSquareAt`).
* Three equal consecutive terms `a i = a (i + 1) = a (i + 2)` give a `3`-power at `(i, 1)`
  (`isPowerAt_one_iff`).
* The identity sequence `n ↦ n` is strictly increasing, so it has no `p`-power for any `p`
  (`not_isPowerAt_of_strictMono`).
* The condition `1 ≤ m` cannot be dropped: for the identity sequence with `p = 2`, `i = 0` and
  `m = 0` the copy condition holds vacuously, although this sequence has no `p`-power for any `p`.
* The condition `2 ≤ p` cannot be dropped: for the identity sequence with `p = 1`, `i = 0` and
  `m = 1` the copy condition holds, although this sequence has no `p`-power for any `p`.
-/

namespace MathlibExtTest.Combinatorics.PowerBlockTest

open InfiniteWord

/-- The sequence `0, 0, 2, 3, 4, …` has a square at `(0, 1)`. -/
example : IsSquareAt (fun n : ℕ => if n < 2 then 0 else n) 0 1 :=
  (isSquareAt_iff _ 0 1).mpr ⟨le_rfl, by decide⟩

/-- The sequence `n ↦ n % 2` has a `3`-power at `(0, 2)`. -/
example : IsPowerAt (fun n : ℕ => n % 2) 3 0 2 :=
  ⟨by decide, by decide, by decide⟩

/-- The block of `n ↦ n % 2` at `(0, 2)` with exponent `3` is three copies of `[0, 1]`. -/
example : factorList (fun n : ℕ => n % 2) (3 * 2) 0 =
    (List.replicate 3 (factorList (fun n : ℕ => n % 2) 2 0)).flatten :=
  ((isPowerAt_iff_factorList _ 3 0 2).mp ⟨by decide, by decide, by decide⟩).2.2

/-- A `3`-power in a sequence `a` gives a nonempty word `w` such that `w w w` is a nonempty
factor of `a`. -/
example {α : Type*} (a : ℕ → α) (i m : ℕ) (h : IsPowerAt a 3 i m) :
    ∃ w : List α, w ≠ [] ∧ IsNonemptyFactor (List.replicate 3 w).flatten a :=
  ((exists_isPowerAt_iff a 3).mp ⟨i, m, h⟩).2

/-- A square-free sequence has no square. -/
example {α : Type*} (a : ℕ → α) (h : MetaMathlibExt.IsInfiniteSquareFreeWord a) (i m : ℕ) :
    ¬ IsSquareAt a i m :=
  (isInfiniteSquareFreeWord_iff_forall_not_isSquareAt a).mp h i m

/-- Three equal consecutive terms give a `3`-power whose copies have length one. -/
example {α : Type*} (a : ℕ → α) (i : ℕ) (h1 : a (i + 1) = a i) (h2 : a (i + 2) = a i) :
    IsPowerAt a 3 i 1 := by
  refine (isPowerAt_one_iff a 3 i).mpr ⟨by decide, fun s hs => ?_⟩
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
  · rfl
  · exact h1
  · exact h2

/-- The identity sequence has no `p`-power. -/
example (p i m : ℕ) : ¬ IsPowerAt (fun n : ℕ => n) p i m :=
  not_isPowerAt_of_strictMono strictMono_id p i m

/-- The condition `1 ≤ m` cannot be dropped: with `m = 0` the copy condition holds vacuously for
the identity sequence, which has no square. -/
example : (∀ s < 2, ∀ t < 0, (fun n : ℕ => n) (0 + s * 0 + t) = (fun n : ℕ => n) (0 + t)) ∧
    ¬ IsSquareAt (fun n : ℕ => n) 0 0 :=
  ⟨fun _ _ t ht => absurd ht (Nat.not_lt_zero t),
    not_isPowerAt_of_strictMono strictMono_id 2 0 0⟩

/-- The condition `2 ≤ p` cannot be dropped: with `p = 1` the copy condition holds at `(0, 1)`
for the identity sequence, which has no `1`-power. -/
example : 1 ≤ 1 ∧
    (∀ s < 1, ∀ t < 1, (fun n : ℕ => n) (0 + s * 1 + t) = (fun n : ℕ => n) (0 + t)) ∧
    ¬ IsPowerAt (fun n : ℕ => n) 1 0 1 :=
  ⟨le_rfl, by decide, not_isPowerAt_of_strictMono strictMono_id 1 0 1⟩

end MathlibExtTest.Combinatorics.PowerBlockTest
