/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesComplete
import Mathlib.RingTheory.PowerSeries.Expand

open PowerSeries MetaMathlibExt

private lemma coeff_one_qEulerProduct_one : coeff 1 (qEulerProduct 1) = -1 := by
  have hp : 1 = pentagonal 1 := by norm_num [pentagonal_def]
  rw [qEulerProduct_one, hp, coeff_pentagonalSeries_pentagonal]
  rfl

private lemma coeff_one_qEulerProduct_of_gt_one {k : ℕ} (hk : 1 < k) :
    coeff 1 (qEulerProduct k) = 0 := by
  rw [qEulerProduct_eq_expand k (by omega),
    coeff_expand_of_not_dvd _ _ _ (by simpa using hk.ne')]

-- Positive nonzero test for `f1_sq_two_dissection`: extract the X^1 coefficient (-2 = -2).
example : coeff 1 (qEulerProduct 1 ^ 2 * qEulerProduct 4 ^ 2 *
      qEulerProduct 8 * qEulerProduct 16 ^ 2) = -2 := by
  rw [f1_sq_two_dissection]
  simp only [map_sub, coeff_one_mul, coeff_one_pow, map_mul, map_pow, coeff_X,
    coeff_one_qEulerProduct_of_gt_one (by decide : 1 < 2),
    coeff_one_qEulerProduct_of_gt_one (by decide : 1 < 4),
    coeff_one_qEulerProduct_of_gt_one (by decide : 1 < 8),
    coeff_one_qEulerProduct_of_gt_one (by decide : 1 < 16),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 4),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 8),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 16),
    constantCoeff_X, map_ofNat]
  norm_num

-- Positive nonzero test for `f1_cube_three_dissection`: extract the X^1 coefficient (-3 = -3).
example : coeff 1 (qEulerProduct 1 ^ 3 * qEulerProduct 3 * qEulerProduct 6 ^ 2 *
      qEulerProduct 9 ^ 3 * qEulerProduct 18 ^ 3) = -3 := by
  rw [f1_cube_three_dissection]
  simp only [map_sub, map_add, coeff_one_mul, coeff_one_pow, map_mul, map_pow, coeff_X,
    coeff_one_qEulerProduct_of_gt_one (by decide : 1 < 3),
    coeff_one_qEulerProduct_of_gt_one (by decide : 1 < 6),
    coeff_one_qEulerProduct_of_gt_one (by decide : 1 < 9),
    coeff_one_qEulerProduct_of_gt_one (by decide : 1 < 18),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 6),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 9),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 18),
    constantCoeff_X, map_ofNat]
  norm_num

-- Positive nonzero test for `overcubicTripleCount_congruences_odd_args` at n = 1, α = 1.
example : (32 : ℤ) ∣ overcubicTripleCount 15 ∧
    (8 : ℤ) ∣ overcubicTripleCount 8505 := by
  have h := overcubicTripleCount_congruences_odd_args 1 1
  exact ⟨Int.modEq_zero_iff_dvd.mp h.1, Int.modEq_zero_iff_dvd.mp h.2.2.2.2⟩

-- Positive nonzero test for `overcubicTripleCount_congruences_two_mod_four_args` at n = 1, α = 1.
example : (16 : ℤ) ∣ overcubicTripleCount 30 ∧
    overcubicTripleCount 738 ≡ overcubicTripleCount 82 [ZMOD 8] := by
  have h := overcubicTripleCount_congruences_two_mod_four_args 1 1
  exact ⟨Int.modEq_zero_iff_dvd.mp h.1, h.2.2.2.2.2.2.2⟩

-- Positive nonzero test for `overcubicTripleCount_congruences_four_mul_args` at n = 1, α = 1.
example : (16 : ℤ) ∣ overcubicTripleCount 60 ∧
    (8 : ℤ) ∣ overcubicTripleCount (64 * 81 ^ 3 + 216 * 81 ^ 2) := by
  have h := overcubicTripleCount_congruences_four_mul_args 1 1
  exact ⟨Int.modEq_zero_iff_dvd.mp h.1,
    Int.modEq_zero_iff_dvd.mp (by simpa using h.2.2.2.2.2.2)⟩

-- Positive nonzero test for `overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour`
-- at n = 1, where `coeff 1 (qEulerProduct 1) = -1` gives residue 4 mod 8.
example : overcubicTripleCount 600 ≡ 4 [ZMOD 8] := by
  have h := overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour 1
  rw [coeff_one_qEulerProduct_one] at h
  exact h.trans (show (4 : ℤ) * -1 ≡ 4 [ZMOD 8] by decide)

-- Positive nonzero test for `overcubicTripleCount_congruences_eight_mod_sixteen_args`
-- at n = 1, α = 1.
example : (8 : ℤ) ∣ overcubicTripleCount 104 ∧
    (8 : ℤ) ∣ overcubicTripleCount 68040 := by
  have h := overcubicTripleCount_congruences_eight_mod_sixteen_args 1 1
  exact ⟨Int.modEq_zero_iff_dvd.mp h.1, Int.modEq_zero_iff_dvd.mp h.2.2.2⟩

-- Negative boundary test 1: odd-argument divisibility by 8 fails at index 1 (since bt(1) = 6).
example : ¬ (overcubicTripleCount 1 ≡ 0 [ZMOD 8]) := by
  have hg := congrArg (coeff 1) overcubicTripleCount_generatingFunction
  simp only [coeff_one_mul, coeff_one_pow, map_mul, map_pow, coeff_one_qEulerProduct_one,
    coeff_one_qEulerProduct_of_gt_one (by decide : 1 < 2),
    coeff_one_qEulerProduct_of_gt_one (by decide : 1 < 4),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 4),
    constantCoeff_mk, coeff_mk, overcubicTripleCount_zero] at hg
  norm_num at hg
  have hbt1 : overcubicTripleCount 1 = 6 := by linarith
  rw [hbt1]
  decide

-- Negative boundary test 2: at 576 * 0 + 24 = 24 (which is ≡ 8 mod 16), bt(24) ≡ 4 ≠ 0 (mod 8),
-- showing that divisibility by 8 fails outside the congruence classes of Theorem 8.
example : ¬ (overcubicTripleCount 24 ≡ 0 [ZMOD 8]) := by
  have h := overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour 0
  simp only [mul_zero, zero_add, coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct le_rfl, mul_one] at h
  intro h0
  exact absurd (h.symm.trans h0) (by decide)
