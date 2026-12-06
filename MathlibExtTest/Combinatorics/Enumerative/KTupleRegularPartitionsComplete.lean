/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import MathlibExt.Combinatorics.Enumerative.KTupleRegularPartitionsComplete

open MetaMathlibExt PowerSeries

local notation "S₅" =>
  boundedBilateralSeries (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1)
local notation "U₂" =>
  positiveUnilateralSeries (fun n => 2 * n ^ 2) (fun n => (-1 : ℤ) ^ n)

-- Positive nonzero test for `qEulerProduct_two_square_identity`:
-- both sides have coefficient `-2` in degree `2`.
example : coeff 2 (qEulerProduct 2 ^ 2) = -2 ∧
    coeff 2 (qEulerProduct 4 * (1 + 2 * U₂)) = -2 := by
  have h0 : coeff 0 (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_qEulerProduct (le_refl 1)
  have hu0 : coeff 0 U₂ = 0 := by rw [coeff_positiveUnilateralSeries]; decide
  have hu1 : coeff 1 U₂ = 0 := by rw [coeff_positiveUnilateralSeries]; decide
  have hu2 : coeff 2 U₂ = -1 := by rw [coeff_positiveUnilateralSeries]; decide
  have hR : coeff 2 (qEulerProduct 4 * (1 + 2 * U₂)) = -2 := by
    rw [qEulerProduct_eq_expand 4 (by decide)]
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_expand, h0, hu0, hu1, hu2]
  exact ⟨by rw [qEulerProduct_two_square_identity, hR], hR⟩

-- Positive nonzero test for `qEulerProduct_fifth_power_identity`:
-- both sides have coefficient `5` in degree `2`.
example : coeff 2 (qEulerProduct 1 ^ 5) = 5 ∧
    coeff 2 (qEulerProduct 2 ^ 2 * S₅) = 5 := by
  have h0 : coeff 0 (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_qEulerProduct (le_refl 1)
  have hs0 : coeff 0 S₅ = 1 := by rw [coeff_boundedBilateralSeries]; decide
  have hs1 : coeff 1 S₅ = -5 := by rw [coeff_boundedBilateralSeries]; decide
  have hs2 : coeff 2 S₅ = 7 := by rw [coeff_boundedBilateralSeries]; decide
  have hf2_0 : coeff 0 (qEulerProduct 2 ^ 2) = 1 := by
    rw [pow_two, qEulerProduct_eq_expand 2 two_ne_zero]
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_expand, h0]
  have hf2_1 : coeff 1 (qEulerProduct 2 ^ 2) = 0 := by
    rw [pow_two, qEulerProduct_eq_expand 2 two_ne_zero]
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_expand, h0]
  have hf2_2 : coeff 2 (qEulerProduct 2 ^ 2) = -2 := by
    rw [pow_two, qEulerProduct_eq_expand 2 two_ne_zero]
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_expand, h0, coeff_pentagonalSeries_one]
  have hR : coeff 2 (qEulerProduct 2 ^ 2 * S₅) = 5 := by
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, hf2_0, hf2_1, hf2_2, hs0, hs1, hs2]
  exact ⟨by rw [qEulerProduct_fifth_power_identity, hR], hR⟩

-- Positive nonzero tests for `tripleTwo_mod_twentyFour`:
-- at `t = 1, n = 0, N = 33` the index is `4`; at `t = 1, n = 0, N = 57` the index is `7`.
example : Nat.ModEq 24 (tripleRegularPartitionCount 2 (9 * 0 + (33 * 1 ^ 2 - 1) / 8)) 0 ∧
    Nat.ModEq 24 (tripleRegularPartitionCount 2 (9 * 0 + (57 * 1 ^ 2 - 1) / 8)) 0 :=
  ⟨tripleTwo_mod_twentyFour 1 0 33 (by decide) (by decide) (Or.inl rfl),
   tripleTwo_mod_twentyFour 1 0 57 (by decide) (by decide) (Or.inr rfl)⟩

-- Positive nonzero tests for `tripleTwo_primePower_mod_eight_and_twentyFour`
-- covering all three residue classes `p ≡ 3, 5, 7 (mod 8)`.
example :
    let idx := 3 ^ (2 * 0 + 1) * 1 + (3 ^ (2 * 0 + 2) - 1) / 8
    Nat.ModEq 8 (tripleRegularPartitionCount 2 idx) 0 ∧
      Nat.ModEq 24 (tripleRegularPartitionCount 2 idx) 0 := by
  have h := tripleTwo_primePower_mod_eight_and_twentyFour 3 1 0 (by decide) (Or.inl rfl) (by decide)
  exact ⟨h.1, h.2 (by decide)⟩

example :
    let idx := 5 ^ (2 * 0 + 1) * 1 + (5 ^ (2 * 0 + 2) - 1) / 8
    Nat.ModEq 8 (tripleRegularPartitionCount 2 idx) 0 ∧
      Nat.ModEq 24 (tripleRegularPartitionCount 2 idx) 0 := by
  have h := tripleTwo_primePower_mod_eight_and_twentyFour 5 1 0 (by decide)
    (Or.inr (Or.inl rfl)) (by decide)
  exact ⟨h.1, h.2 (by decide)⟩

example :
    let idx := 7 ^ (2 * 0 + 1) * 1 + (7 ^ (2 * 0 + 2) - 1) / 8
    Nat.ModEq 8 (tripleRegularPartitionCount 2 idx) 0 ∧
      Nat.ModEq 24 (tripleRegularPartitionCount 2 idx) 0 := by
  have h := tripleTwo_primePower_mod_eight_and_twentyFour 7 1 0 (by decide)
    (Or.inr (Or.inr rfl)) (by decide)
  exact ⟨h.1, h.2 (by decide)⟩

-- Positive nonzero test for `tripleTwo_nine_primePower_mod_twentyFour`:
-- `p = 5 ≠ 3`, `n = 1`, `α = 0` gives index `73`.
example : Nat.ModEq 24
    (tripleRegularPartitionCount 2 (9 * 5 ^ (2 * 0 + 1) * 1 + (9 * 5 ^ (2 * 0 + 2) - 1) / 8)) 0 :=
  tripleTwo_nine_primePower_mod_twentyFour 5 1 0 (by decide) (Or.inr (Or.inl rfl))
    (by decide) (by decide)

-- Negative boundary test 1 for `tripleTwo_primePower_mod_eight_and_twentyFour`:
-- for `p = 3` (prime, `3 % 8 = 3`), `α = 0`, and `n = 0`, all hypotheses except `¬ p ∣ n` hold,
-- and the index `3^1 * 0 + (3^2 - 1) / 8 = 1` is triangular, so `T_2(1)` is odd and `≢ 0 (mod 8)`.
example :
    Nat.Prime 3 ∧ (3 % 8 = 3 ∨ 3 % 8 = 5 ∨ 3 % 8 = 7) ∧ 3 ∣ 0 ∧
      ¬ Nat.ModEq 8
        (tripleRegularPartitionCount 2 (3 ^ (2 * 0 + 1) * 0 + (3 ^ (2 * 0 + 2) - 1) / 8)) 0 := by
  refine ⟨by decide, Or.inl rfl, by decide, ?_⟩
  have hodd : tripleRegularPartitionCount 2 1 % 2 = 1 :=
    (tripleTwo_odd_iff_triangular 1).mpr ⟨1, by decide⟩
  intro hmod
  change tripleRegularPartitionCount 2 1 % 8 = 0 at hmod
  omega

-- Negative boundary test 2 for `tripleTwo_mod_twentyFour`:
-- for `t = 1` (`0 < 1`, `gcd 1 6 = 1`), `n = 0`, and `N = 9` (outside `{33, 57}` while still
-- satisfying `8 ∣ N * t^2 - 1`), the index `9 * 0 + (9 * 1^2 - 1) / 8 = 1` gives an odd count,
-- hence `T_2(1) ≢ 0 (mod 24)`.
example :
    0 < 1 ∧ Nat.gcd 1 6 = 1 ∧ 8 ∣ 9 * 1 ^ 2 - 1 ∧
      ¬ Nat.ModEq 24 (tripleRegularPartitionCount 2 (9 * 0 + (9 * 1 ^ 2 - 1) / 8)) 0 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hodd : tripleRegularPartitionCount 2 1 % 2 = 1 :=
    (tripleTwo_odd_iff_triangular 1).mpr ⟨1, by decide⟩
  intro hmod
  change tripleRegularPartitionCount 2 1 % 24 = 0 at hmod
  omega
