/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesComplete

set_option autoImplicit false

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.DiagonalSequencesComplete

open MetaMathlibExt

-- Positive checks at small concrete partitions.

private def p4 : Nat.Partition 4 :=
  ⟨{3, 1}, by simp, by decide⟩

example :
    ∃ q, 0 < q ∧ ∃ s : ℕ → ℕ,
      diagonalSequence p4.parts = diagonalOfList (diagonalNormalForm q s) ∧
      q * (q + 1) / 2 + ∑ k ∈ Finset.Icc 1 q, k * s k = 4 := by
  obtain ⟨q, hq, s, hd, hsum, _⟩ := exists_unique_diagonalNormalForm (by omega) p4
  exact ⟨q, hq, s, hd, hsum⟩

example :
    (diagonalClassOf (3 * 4 / 2 + ∑ j ∈ Finset.Icc 1 3, j * (if j = 1 then 2 else 0))
        (diagonalOfList (diagonalNormalForm 3 (fun j => if j = 1 then 2 else 0)))).card =
      (diagonalClassOf (1 * 2 / 2 + ∑ j ∈ Finset.Icc 1 1, j * (if j = 1 then 2 else 0))
        (diagonalOfList (diagonalNormalForm 1 (fun j => if j = 1 then 2 else 0)))).card :=
  card_diagonalClassOf_truncate 3 1 (fun j => if j = 1 then 2 else 0) le_rfl (by omega)
    (by simp) (fun j hj => by simp only [Finset.mem_Ioc] at hj; simp [show j ≠ 1 by omega])

example :
    ((diagonalClass p4).filter fun β => β.parts.card = 3).card = 1 := by
  have h := card_diagonalClass_filter_card_parts_eq_of_lt p4 2 3 3
    (fun j hj => by
      have : j = 1 ∨ j = 2 := by simp only [Finset.mem_Icc] at hj; omega
      rcases this with rfl | rfl <;> decide)
    (by decide) (by decide) (by decide) (by omega)
  rw [h]
  decide

-- Negative check: `2 ≤ s k` is necessary in `card_diagonalClassOf_truncate`
-- (at `q = 2, k = 1, s 1 = 1, s 2 = 0`, normal form `[1, 2, 1]` has class size `3`
-- whereas `[1, 1]` has class size `2`).
example :
    (diagonalClassOf (2 * 3 / 2 + ∑ j ∈ Finset.Icc 1 2, j * (if j = 1 then 1 else 0))
        (diagonalOfList (diagonalNormalForm 2 (fun j => if j = 1 then 1 else 0)))).card ≠
      (diagonalClassOf (1 * 2 / 2 + ∑ j ∈ Finset.Icc 1 1, j * (if j = 1 then 1 else 0))
        (diagonalOfList (diagonalNormalForm 1 (fun j => if j = 1 then 1 else 0)))).card := by
  have h1 : (diagonalClass p4).card = 3 := by
    have := card_diagonalClass_eq_prod_choose p4 2 3
      (fun j hj => by
        have : j = 1 ∨ j = 2 := by simp only [Finset.mem_Icc] at hj; omega
        rcases this with rfl | rfl <;> decide)
      (by decide) (by decide) (by decide)
    rw [this]; decide
  have h2 : (diagonalClass (⟨{2}, by simp, by decide⟩ : Nat.Partition 2)).card = 2 := by
    have := card_diagonalClass_eq_prod_choose (⟨{2}, by simp, by decide⟩ : Nat.Partition 2) 1 2
      (fun j hj => by
        have : j = 1 := by simp only [Finset.mem_Icc] at hj; omega
        subst this; decide)
      (by decide) (by decide) (by decide)
    rw [this]; decide
  have h4 : 2 * 3 / 2 + ∑ j ∈ Finset.Icc 1 2, j * (if j = 1 then 1 else 0) = 4 := by decide
  have h2' : 1 * 2 / 2 + ∑ j ∈ Finset.Icc 1 1, j * (if j = 1 then 1 else 0) = 2 := by decide
  rw [h4, h2']
  have hd4 : diagonalOfList (diagonalNormalForm 2 (fun j => if j = 1 then 1 else 0)) =
      diagonalSequence p4.parts := by
    have hnf4 : diagonalNormalForm 2 (fun j => if j = 1 then 1 else 0) = [1, 2, 1] := by decide
    rw [hnf4]
    funext m
    rcases m with _ | _ | _ | _ | m''
    · decide
    · decide
    · decide
    · decide
    · have hl : diagonalOfList [1, 2, 1] (m'' + 4) = 0 := by
        simp [diagonalOfList]
      have hr : diagonalSequence p4.parts (m'' + 4) = 0 := by
        rw [diagonalSequence, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hle
        simp only [Finset.mem_Icc] at hi
        have hcnt : Multiset.countP (fun x => m'' + 4 + 1 - i ≤ x) p4.parts =
            (if m'' + 4 + 1 - i ≤ 3 then 1 else 0) + (if m'' + 4 + 1 - i ≤ 1 then 1 else 0) := by
          change Multiset.countP (fun x => m'' + 4 + 1 - i ≤ x) (3 ::ₘ 1 ::ₘ 0) = _
          simp only [Multiset.countP_cons, Multiset.countP_zero, zero_add, add_comm]
        rw [hcnt] at hle
        split_ifs at hle <;> omega
      rw [hl, hr]
  have hd2 : diagonalOfList (diagonalNormalForm 1 (fun j => if j = 1 then 1 else 0)) =
      diagonalSequence (⟨{2}, by simp, by decide⟩ : Nat.Partition 2).parts := by
    have hnf2 : diagonalNormalForm 1 (fun j => if j = 1 then 1 else 0) = [1, 1] := by decide
    rw [hnf2]
    funext m
    rcases m with _ | _ | _ | m''
    · decide
    · decide
    · decide
    · have hl : diagonalOfList [1, 1] (m'' + 3) = 0 := by
        simp [diagonalOfList]
      have hr : diagonalSequence (⟨{2}, by simp, by decide⟩ : Nat.Partition 2).parts (m'' + 3) =
          0 := by
        rw [diagonalSequence, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hle
        simp only [Finset.mem_Icc] at hi
        have hcnt : Multiset.countP (fun x => m'' + 3 + 1 - i ≤ x) ({2} : Multiset ℕ) =
            if m'' + 3 + 1 - i ≤ 2 then 1 else 0 := by
          change Multiset.countP (fun x => m'' + 3 + 1 - i ≤ x) (2 ::ₘ 0) = _
          simp only [Multiset.countP_cons, Multiset.countP_zero, zero_add]
        rw [hcnt] at hle
        split_ifs at hle <;> omega
      rw [hl, hr]
  rw [hd4, hd2]
  change (diagonalClass p4).card ≠
    (diagonalClass (⟨{2}, by simp, by decide⟩ : Nat.Partition 2)).card
  rw [h1, h2]
  omega

end MathlibExtTest.Combinatorics.Enumerative.Partition.DiagonalSequencesComplete
