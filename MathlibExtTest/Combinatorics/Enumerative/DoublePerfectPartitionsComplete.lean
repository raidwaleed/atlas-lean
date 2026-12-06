/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsComplete

open MetaMathlibExt

-- Positive test for `doublePerfect_form`: (1^3, 2^2) is double-perfect of order 1 for N = 7.
private theorem dp_one_seven_alt : IsDoublePerfectOfOrder 1 7 {1, 1, 1, 2, 2} := by
  apply (isDoublePerfect_one_iff 7 (by decide) _).mpr
  refine ⟨{1, 2, 2}, ?_, Or.inl ⟨by decide, by decide⟩⟩
  unfold IsPerfectPartition subpartitionCount
  decide +kernel

example : ∃ q₁ q₂ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ 1 ≤ q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧ (q₁ ≠ 3 → q₂ = 1) ∧
    ({1, 1, 1, 2, 2} : Multiset ℕ) = Multiset.replicate q₁ 1 + Multiset.replicate q₂ 2 +
      (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 2 * q₂ - 1) * ·) :=
  doublePerfect_form 7 (by decide) {1, 1, 1, 2, 2} dp_one_seven_alt

-- Positive test for `doublePerfect_lee_forms` on the same partition.
example :
    (∃ q₂ : ℕ, ∃ qs : List ℕ, 1 < q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
      ({1, 1, 1, 2, 2} : Multiset ℕ) = Multiset.replicate 3 1 + Multiset.replicate q₂ 2 +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((2 * (q₂ + 1)) * ·)) ∨
    (∃ q₁ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ (∀ q ∈ qs, 1 ≤ q) ∧
      ({1, 1, 1, 2, 2} : Multiset ℕ) = Multiset.replicate q₁ 1 + {2} +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 1) * ·)) :=
  doublePerfect_lee_forms 7 (by decide) {1, 1, 1, 2, 2} dp_one_seven_alt

-- Positive tests for `doublePerfect_ncard` in both modular branches (n = 5 and n = 7).
example : ({l | IsDoublePerfectOfOrder 1 5 l}.ncard : ℤ) = 1 := by
  rw [doublePerfect_ncard 5 (by decide)]
  decide

example : ({l | IsDoublePerfectOfOrder 1 7 l}.ncard : ℤ) = 3 := by
  rw [doublePerfect_ncard 7 (by decide)]
  decide

-- Positive test for `typeADoublePerfect_forms`: (1^5, 2) is Type-A double-perfect of order 1 for 7.
example :
    (∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ (1 + 1) * as.prod = 7 - 1 ∧
      ({1, 1, 1, 1, 1, 2} : Multiset ℕ) =
        Multiset.replicate (1 + 1) 1 + perfectPartitionOfFactorization ((1 + 1) :: as)) ∨
    (∃ as : List ℕ, (∀ a ∈ as, 2 ≤ a) ∧ as.prod = 7 - 1 ∧ as.head? ≠ some (1 + 1) ∧
      ({1, 1, 1, 1, 1, 2} : Multiset ℕ) = perfectPartitionOfFactorization as + {1 + 1}) :=
  typeADoublePerfect_forms 1 7 (by decide) (by decide) _ isTypeADoublePerfect_one_seven

-- Positive tests for `typeADoublePerfect_ncard` (r = 2, N = 8 gives 2; r = 1, N = 7 gives 3).
example : ({l | IsTypeADoublePerfect 2 8 l}.ncard : ℤ) = 2 := by
  rw [typeADoublePerfect_ncard 2 8 (by decide) (by decide)]
  decide

example : ({l | IsTypeADoublePerfect 1 7 l}.ncard : ℤ) = 3 := by
  rw [typeADoublePerfect_ncard 1 7 (by decide) (by decide)]
  decide

-- Positive test for `isDoublePerfectOfOrder_add_largest`:
-- adding 3 to (1^2, 2, 3) gives (1^2, 2, 3^2).
example : IsDoublePerfectOfOrder 1 10 {1, 1, 2, 3, 3} := by
  have h7 : IsDoublePerfectOfOrder 1 7 {1, 1, 2, 3} := by
    apply (isDoublePerfect_one_iff 7 (by decide) _).mpr
    refine ⟨{1, 1, 3}, ?_, Or.inr ⟨by decide, by decide⟩⟩
    unfold IsPerfectPartition subpartitionCount
    decide +kernel
  have h := isDoublePerfectOfOrder_add_largest.1 1 7 (by decide) (by decide) {1, 1, 2, 3} h7
    (by decide)
  have hsup : ({1, 1, 2, 3} : Multiset ℕ).sup = 3 := by decide
  rw [hsup] at h
  exact h

-- Positive test for `halvedPerfect_isDoublePerfect_not_typeA`:
-- r = 5, N = 23, b = [2, 2, 3], c = [3] yields (1, 2, 4^2, 6^2), which is Type B.
example :
    IsDoublePerfectOfOrder 5 23
        (perfectPartitionOfFactorization [2, 2, 3] +
          (perfectPartitionOfFactorization [3]).map (6 * ·)) ∧
      ¬ IsTypeADoublePerfect 5 23
        (perfectPartitionOfFactorization [2, 2, 3] +
          (perfectPartitionOfFactorization [3]).map (6 * ·)) :=
  halvedPerfect_isDoublePerfect_not_typeA 5 23 (by decide) [2, 2, 3] [3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- Positive test for `typeBDoublePerfect_ncard`:
-- for r = 5 and N = 23, there are 4 Type-B partitions.
example : ({l | IsDoublePerfectOfOrder 5 23 l ∧ ¬ IsTypeADoublePerfect 5 23 l}.ncard : ℤ) = 4 := by
  rw [typeBDoublePerfect_ncard 5 23 (by decide) (by decide)]
  decide

-- Positive test for `doublePerfectOfOrder_ncard`: for r = 5 and N = 23, total count is 10.
example : ({l | IsDoublePerfectOfOrder 5 23 l}.ncard : ℤ) = 10 := by
  rw [doublePerfectOfOrder_ncard 5 23 (by decide) (by decide)]
  decide

-- Negative boundary test 1: for N = 3 (violating 4 ≤ N), (1^3) is double-perfect of order 1,
-- yet it does not have Lee's form because Lee's form always contains a part 2.
example : IsDoublePerfectOfOrder 1 3 {1, 1, 1} ∧
    ¬ ∃ q₁ q₂ : ℕ, ∃ qs : List ℕ, 2 ≤ q₁ ∧ 1 ≤ q₂ ∧ (∀ q ∈ qs, 1 ≤ q) ∧ (q₁ ≠ 3 → q₂ = 1) ∧
      ({1, 1, 1} : Multiset ℕ) = Multiset.replicate q₁ 1 + Multiset.replicate q₂ 2 +
        (perfectPartitionOfFactorization (qs.map (· + 1))).map ((q₁ + 2 * q₂ - 1) * ·) := by
  constructor
  · unfold IsDoublePerfectOfOrder subpartitionCount
    decide
  · rintro ⟨q₁, q₂, qs, _, hq₂, _, _, heq⟩
    have h2 : (2 : ℕ) ∈ ({1, 1, 1} : Multiset ℕ) := by
      rw [heq]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
        (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
    exact (by decide : (2 : ℕ) ∉ ({1, 1, 1} : Multiset ℕ)) h2

-- Negative boundary test 2: for n = 3 (violating 4 ≤ n), Lee's count formula gives f(2) = 1,
-- whereas both {1, 1, 1} and {1, 2} are double-perfect of order 1, so the true count is ≥ 2 ≠ 1.
example : ({l | IsDoublePerfectOfOrder 1 3 l}.ncard : ℤ) ≠
    if 3 % 4 = 1 then
      (orderedFactorizationCount (3 - 1) : ℤ) - orderedFactorizationCount ((3 - 1) / 4)
    else orderedFactorizationCount (3 - 1) := by
  have h1 : IsDoublePerfectOfOrder 1 3 {1, 1, 1} := by
    unfold IsDoublePerfectOfOrder subpartitionCount; decide
  have h2 : IsDoublePerfectOfOrder 1 3 {1, 2} := by
    unfold IsDoublePerfectOfOrder subpartitionCount; decide
  have hfin : {l | IsDoublePerfectOfOrder 1 3 l}.Finite := by
    have hsub : {l | IsDoublePerfectOfOrder 1 3 l} ⊆
        Set.range (Nat.Partition.parts : (3 : ℕ).Partition → Multiset ℕ) :=
      fun l hl => ⟨⟨l, fun ha => hl.1 _ ha, hl.2.1⟩, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hsub2 : ({({1, 1, 1} : Multiset ℕ), {1, 2}} : Set (Multiset ℕ)) ⊆
      {l | IsDoublePerfectOfOrder 1 3 l} := by
    intro l hl
    rcases hl with rfl | rfl
    · exact h1
    · exact h2
  have hle := Set.ncard_le_ncard hsub2 hfin
  have hpair : ({({1, 1, 1} : Multiset ℕ), {1, 2}} : Set (Multiset ℕ)).ncard = 2 :=
    Set.ncard_pair (by decide)
  have hrhs : (if 3 % 4 = 1 then
      (orderedFactorizationCount (3 - 1) : ℤ) - orderedFactorizationCount ((3 - 1) / 4)
    else orderedFactorizationCount (3 - 1)) = 1 := by decide
  rw [hrhs]
  omega

-- Negative boundary test 3: for r = 1, n = 3 (violating 2 * (r + 1) ≤ n), (1^3) is double-perfect
-- with largest part 1 ≠ 2, yet adding a copy of 1 gives (1^4), which is not double-perfect.
example : IsDoublePerfectOfOrder 1 3 {1, 1, 1} ∧
    ({1, 1, 1} : Multiset ℕ).sup ≠ 1 + 1 ∧
    ¬ IsDoublePerfectOfOrder 1 4 ({1, 1, 1} + {({1, 1, 1} : Multiset ℕ).sup}) := by
  refine ⟨by unfold IsDoublePerfectOfOrder subpartitionCount; decide, by decide, ?_⟩
  intro h
  have hc := h.2.2 2 (by decide)
  change subpartitionCount ({1, 1, 1} + {({1, 1, 1} : Multiset ℕ).sup}) 2 = 2 at hc
  exact (by decide : subpartitionCount ({1, 1, 1} + {({1, 1, 1} : Multiset ℕ).sup}) 2 ≠ 2) hc
