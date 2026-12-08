/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicOrIndexTwoOfSquareNormalizedSumComplete
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open MathlibExt.GroupTheory.CyclicOrIndexTwoOfSquareNormalizedSumWanted

namespace MathlibExtTest.GroupTheory.CyclicOrIndexTwoOfSquareNormalizedSumComplete

/-- Positive test on the cyclic group `Multiplicative (ZMod 4)` (`σ = 11 / 16 ≥ 1 / 3`). -/
example :
    IsCyclic (Multiplicative (ZMod 4)) ∨
      ∃ x : Multiplicative (ZMod 4), (Subgroup.zpowers x).index = 2 := by
  refine cyclic_or_index_two_of_square_normalized_sum_ge_third (Multiplicative (ZMod 4)) ?_
  have hcard : Fintype.card (Multiplicative (ZMod 4)) = 4 := by decide
  have hsum : Group.sumOfElementOrders (Multiplicative (ZMod 4)) = 11 := by
    rw [Group.sumOfElementOrders]
    have h0 : orderOf (Multiplicative.ofAdd (0 : ZMod 4)) = 1 := by simp
    have h1 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have h2 : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 := by
      rw [orderOf_ofAdd_eq_addOrderOf]
      exact addOrderOf_eq_iff (by omega) |>.mpr ⟨by decide, fun m hm hm0 => by
        interval_cases m; decide⟩
    have h3 : orderOf (Multiplicative.ofAdd (3 : ZMod 4)) = 4 := by
      rw [orderOf_ofAdd_eq_addOrderOf]
      exact addOrderOf_eq_iff (by omega) |>.mpr ⟨by decide, fun m hm hm0 => by
        interval_cases m <;> decide⟩
    have huniv : (Finset.univ : Finset (Multiplicative (ZMod 4))) =
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
          Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} := by
      decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, h2, h3]
    rfl
  rw [Group.squareNormalizedSumOfElementOrders, hcard, hsum]
  norm_num

/-- Positive test on the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`
(`σ = 7 / 16 ≥ 1 / 3`), which is non-cyclic and has an index-2 cyclic subgroup. -/
example :
    IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) ∨
      ∃ x : Multiplicative (ZMod 2 × ZMod 2), (Subgroup.zpowers x).index = 2 := by
  refine cyclic_or_index_two_of_square_normalized_sum_ge_third
    (Multiplicative (ZMod 2 × ZMod 2)) ?_
  have hcard : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
  have hord : ∀ x : Multiplicative (ZMod 2 × ZMod 2),
      orderOf x = if x = 1 then 1 else 2 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · exact orderOf_eq_iff (by omega) |>.mpr ⟨by revert x; decide, fun m hm hm0 => by
        interval_cases m
        simpa using hx⟩
  have hsum : Group.sumOfElementOrders (Multiplicative (ZMod 2 × ZMod 2)) = 7 := by
    rw [Group.sumOfElementOrders]
    simp_rw [hord]
    decide
  rw [Group.squareNormalizedSumOfElementOrders, hcard, hsum]
  norm_num

/-- Negative boundary test: `Multiplicative (ZMod 3 × ZMod 3)` has `σ = 25 / 81 < 1 / 3`,
is not cyclic, and has no subgroup of index `2` (since `2 ∤ 9`). -/
example :
    Group.squareNormalizedSumOfElementOrders (Multiplicative (ZMod 3 × ZMod 3)) < 1 / 3 ∧
      ¬ (IsCyclic (Multiplicative (ZMod 3 × ZMod 3)) ∨
        ∃ x : Multiplicative (ZMod 3 × ZMod 3), (Subgroup.zpowers x).index = 2) := by
  have hcard : Fintype.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by decide
  have hord : ∀ x : Multiplicative (ZMod 3 × ZMod 3),
      orderOf x = if x = 1 then 1 else 3 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · exact orderOf_eq_iff (by omega) |>.mpr ⟨by revert x; decide, fun m hm hm0 => by
        interval_cases m
        · simpa using hx
        · intro h2
          have h3 : x ^ 3 = 1 := by revert x; decide
          rw [pow_succ, h2, one_mul] at h3
          exact hx h3⟩
  have hsum : Group.sumOfElementOrders (Multiplicative (ZMod 3 × ZMod 3)) = 25 := by
    rw [Group.sumOfElementOrders]
    simp_rw [hord]
    decide
  refine ⟨?_, ?_⟩
  · rw [Group.squareNormalizedSumOfElementOrders, hcard, hsum]
    norm_num
  · rintro (hcyc | ⟨x, hx⟩)
    · obtain ⟨g, hg⟩ := hcyc
      have hord_g : orderOf g = 9 := by
        rw [← Nat.card_zpowers]
        have htop : Subgroup.zpowers g = ⊤ := by
          ext y
          simp only [Subgroup.mem_top, iff_true]
          exact Subgroup.mem_zpowers_iff.mpr (hg y)
        rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, hcard]
      have hle := hord g
      split_ifs at hle <;> omega
    · have hlag := Subgroup.index_mul_card (Subgroup.zpowers x)
      rw [hx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hlag
      omega

end MathlibExtTest.GroupTheory.CyclicOrIndexTwoOfSquareNormalizedSumComplete
