/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OverpartitionsOddPartsComplete
import MathlibExt.Combinatorics.Enumerative.Partition.DistinctPartsPentagonalRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.MercaSignedTriangularSum

open MetaMathlibExt

namespace OverpartitionsOddPartsCompleteTest

private lemma overpartition_zero : Nat.card (Nat.Overpartition 0) = 1 := by
  have h := overpartitionOdd_even_eq_sum_overpartition 0
  have hS : ((Finset.Icc 1 0).filter fun k => 2 * k ^ 2 ≤ 0) = ∅ := by decide
  rw [hS, Finset.sum_empty, mul_zero, add_zero, overpartitionOddPartsCount_zero] at h
  exact h.symm

private lemma po_one : overpartitionOddPartsCount 1 = 2 := by
  have h := overpartitionOdd_odd_eq_two_mul_sum_overpartition 0
  have hS : ((Finset.range 1).filter fun k => 2 * k * (k + 1) ≤ 0) = {0} := by decide
  rw [hS, Finset.sum_singleton] at h
  simp only [mul_zero, zero_mul, Nat.sub_zero, zero_add] at h
  rw [overpartition_zero] at h
  exact h

private lemma po_two : overpartitionOddPartsCount 2 = 2 := by
  have h := overpartitionOdd_triangular_recurrence 2
  have hS : ((Finset.range 3).filter fun k => k * (k + 1) / 2 ≤ 2) = {0, 1} := by decide
  have hR : (if (2 : ℕ) ∈ (Finset.range 3).image (fun m => m * (m + 1) / 2)
      then (1 : ℤ) else 0) = 0 := by decide
  rw [hS, hR] at h
  simp [po_one] at h
  omega

private lemma po_three : overpartitionOddPartsCount 3 = 4 := by
  have h := overpartitionOdd_triangular_recurrence 3
  have hS : ((Finset.range 4).filter fun k => k * (k + 1) / 2 ≤ 3) = {0, 1, 2} := by decide
  have hR : (if (3 : ℕ) ∈ (Finset.range 4).image (fun m => m * (m + 1) / 2)
      then (1 : ℤ) else 0) = 1 := by decide
  rw [hS, hR] at h
  simp [po_two, overpartitionOddPartsCount_zero] at h
  omega

private lemma po_four : overpartitionOddPartsCount 4 = 6 := by
  have h := overpartitionOdd_triangular_recurrence 4
  have hS : ((Finset.range 5).filter fun k => k * (k + 1) / 2 ≤ 4) = {0, 1, 2} := by decide
  have hR : (if (4 : ℕ) ∈ (Finset.range 5).image (fun m => m * (m + 1) / 2)
      then (1 : ℤ) else 0) = 0 := by decide
  rw [hS, hR] at h
  simp [po_three, po_one] at h
  omega

/-! ### Positive nonzero tests for every public theorem -/

example :
    distinctEvenPartsCount 0 = 1 ∧ distinctOddPartsCount 0 = 1 ∧
      partsNotTwoModFourCount 0 = 1 ∧ distinctPartsBipartitionCount 0 = 1 :=
  distinctEvenParts_distinctOddParts_partsNotTwoModFour_bipartition_zero

example :
    ∑ j ∈ (Finset.range 3).filter (fun j => j * (j + 1) / 2 ≤ 2),
        (-1 : ℤ) ^ ((j + 1) / 2) * (distinctEvenPartsCount (2 - j * (j + 1) / 2) : ℤ) = 1 := by
  rw [distinctEvenParts_triangular_recurrence 2]
  decide

example :
    ∑ j ∈ (Finset.range 4).filter (fun j => j * (j + 1) / 2 ≤ 3),
        (-1 : ℤ) ^ ((j + 1) / 2) * (distinctEvenPartsCount (3 - j * (j + 1) / 2) : ℤ) = 0 := by
  rw [distinctEvenParts_triangular_recurrence 3]
  decide

example :
    overpartitionOddPartsCount 3 = 4 ∧
      ∑ k ∈ (Finset.range 4).filter (fun k => k * (k + 1) / 2 ≤ 3),
        distinctOddPartsCount (3 - k * (k + 1) / 2) = 4 := by
  refine ⟨po_three, ?_⟩
  rw [← overpartitionOdd_eq_sum_distinctOddParts_triangular 3, po_three]

example :
    (overpartitionOddPartsCount 2 : ℤ) = 2 ∧
      ∑ k ∈ (Finset.Icc (-2 : ℤ) 2).filter (fun k : ℤ => 2 * k ^ 2 ≤ 2),
        (-1 : ℤ) ^ k.natAbs * (Nat.card (Nat.Overpartition (2 - (2 * k ^ 2).toNat)) : ℤ) = 2 := by
  have h := overpartitionOdd_eq_sum_overpartition_square 2
  rw [po_two] at h
  exact ⟨by exact_mod_cast po_two, h.symm⟩

example :
    overpartitionOddPartsCount (2 * 1 + 1) = 4 ∧
      2 * ∑ k ∈ (Finset.range 2).filter (fun k => 2 * k * (k + 1) ≤ 1),
        Nat.card (Nat.Overpartition (1 - 2 * k * (k + 1))) = 4 := by
  have h := overpartitionOdd_odd_eq_two_mul_sum_overpartition 1
  rw [show 2 * 1 + 1 = 3 by decide, po_three] at h
  exact ⟨po_three, h.symm⟩

example :
    overpartitionOddPartsCount (2 * 2) = 6 ∧
      Nat.card (Nat.Overpartition 2) +
        2 * ∑ k ∈ (Finset.Icc 1 2).filter (fun k => 2 * k ^ 2 ≤ 2),
          Nat.card (Nat.Overpartition (2 - 2 * k ^ 2)) = 6 := by
  have h := overpartitionOdd_even_eq_sum_overpartition 2
  rw [show 2 * 2 = 4 by decide, po_four] at h
  exact ⟨po_four, h.symm⟩

example :
    overpartitionOddPartsCount 3 = 4 ∧
      ∑ k ∈ (Finset.range 4).filter (fun k => k * (k + 1) / 2 ≤ 3),
        partsNotTwoModFourCount (3 - k * (k + 1) / 2) = 4 := by
  refine ⟨po_three, ?_⟩
  rw [← overpartitionOdd_eq_sum_partsNotTwoModFour_triangular 3, po_three]

example :
    ∑ k ∈ (Finset.range 4).filter (fun k => k * (k + 1) / 2 ≤ 3),
        (-1 : ℤ) ^ ((k + 1) / 2) * (overpartitionOddPartsCount (3 - k * (k + 1) / 2) : ℤ) = 1 ∧
      ∑ k ∈ (Finset.Icc (-3 : ℤ) 3).filter (fun k : ℤ => k * (3 * k + 1) ≤ 3),
        (-1 : ℤ) ^ k.natAbs *
          ((Nat.Partition.distincts (3 - (k * (3 * k + 1)).toNat)).card : ℤ) = 1 := by
  have h := overpartitionOdd_triangular_sum_eq_distincts 3
  have hrhs0 := distincts_pentagonal_recurrence 3
  have hval : (if (3 : ℕ) ∈ (Finset.range 4).image (fun m => m * (m + 1) / 2)
      then (1 : ℤ) else 0) = 1 := by decide
  rw [hval] at hrhs0
  exact ⟨h.trans hrhs0, hrhs0⟩

/-! ### Negative boundary tests -/

/-- Replacing overpartitions with ordinary partitions in
`overpartitionOdd_eq_sum_overpartition_square` fails at `n = 1` (`2 ≠ 1`). -/
example :
    (overpartitionOddPartsCount 1 : ℤ) ≠
      ∑ k ∈ (Finset.Icc (-1 : ℤ) 1).filter (fun k : ℤ => 2 * k ^ 2 ≤ 1),
        (-1 : ℤ) ^ k.natAbs * (Fintype.card (Nat.Partition (1 - (2 * k ^ 2).toNat)) : ℤ) := by
  have hS : ((Finset.Icc (-1 : ℤ) 1).filter fun k : ℤ => 2 * k ^ 2 ≤ 1) = {0} := by decide
  rw [po_one, hS, Finset.sum_singleton]
  simp

/-- Starting the sum at `k = 0` in `overpartitionOdd_even_eq_sum_overpartition` fails at `n = 0`
(`1 ≠ 3`). -/
example :
    overpartitionOddPartsCount (2 * 0) ≠
      Nat.card (Nat.Overpartition 0) +
        2 * ∑ k ∈ (Finset.Icc 0 0).filter (fun k => 2 * k ^ 2 ≤ 0),
          Nat.card (Nat.Overpartition (0 - 2 * k ^ 2)) := by
  have hS : ((Finset.Icc 0 0).filter fun k => 2 * k ^ 2 ≤ 0) = {0} := by decide
  rw [hS, Finset.sum_singleton]
  simp only [mul_zero, zero_pow two_ne_zero, Nat.sub_zero]
  rw [overpartitionOddPartsCount_zero, overpartition_zero]
  decide

/-- Extending the left-hand sum of `overpartitionOdd_triangular_sum_eq_distincts` to negative
indices doubles the `n = 0` value (`2 ≠ 1`). -/
example :
    ∑ k ∈ (Finset.Icc (-1 : ℤ) 0).filter (fun k : ℤ => k * (k + 1) / 2 ≤ 0),
        (-1 : ℤ) ^ ((k + 1) / 2).natAbs *
          (overpartitionOddPartsCount (0 - (k * (k + 1) / 2).toNat) : ℤ)
      ≠ ∑ k ∈ (Finset.Icc (0 : ℤ) 0).filter (fun k : ℤ => k * (3 * k + 1) ≤ 0),
          (-1 : ℤ) ^ k.natAbs *
            ((Nat.Partition.distincts (0 - (k * (3 * k + 1)).toNat)).card : ℤ) := by
  have hL : ((Finset.Icc (-1 : ℤ) 0).filter fun k : ℤ => k * (k + 1) / 2 ≤ 0) = {-1, 0} := by
    decide
  have hR := distincts_pentagonal_recurrence 0
  have hRval : (if (0 : ℕ) ∈ (Finset.range 1).image (fun m => m * (m + 1) / 2)
      then (1 : ℤ) else 0) = 1 := by decide
  rw [hRval] at hR
  have hR' : ∑ k ∈ (Finset.Icc (0 : ℤ) 0).filter (fun k : ℤ => k * (3 * k + 1) ≤ 0),
      (-1 : ℤ) ^ k.natAbs *
        ((Nat.Partition.distincts (0 - (k * (3 * k + 1)).toNat)).card : ℤ) = 1 := by
    simpa using hR
  rw [hL, hR']
  simp [overpartitionOddPartsCount_zero]

end OverpartitionsOddPartsCompleteTest
