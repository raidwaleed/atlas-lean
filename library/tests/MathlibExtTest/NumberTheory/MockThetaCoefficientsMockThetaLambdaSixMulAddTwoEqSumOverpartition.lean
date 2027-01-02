/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaLambdaSixMulAddTwoEqSumOverpartition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A coefficient involving both sums for `λ`

At degree `38`, the first positive triangular and square shifts contribute separately and together.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory

private noncomputable abbrev P : ℕ → ℤ :=
  fun n => coeff n ((qEulerProduct 2 * invOfUnit (qEulerProduct 1 ^ 2) 1) ^ 3)

example : coeff 38 mockThetaLambda = 3 * P 6 - 15 * P 3 + 18 := by
  have h := mockThetaLambda_six_mul_add_two_eq_sum_overpartition 6
  change coeff 38 mockThetaLambda =
    3 * (∑ m ∈ (Finset.range 7).filter (fun m => 3 * m * (m + 1) / 2 ≤ 6),
      (-1) ^ m * (2 * m + 1 : ℤ) * P (6 - 3 * m * (m + 1) / 2)) +
    6 * (∑ m ∈ Finset.range 7, ∑ k ∈ (Finset.Icc 1 6).filter
      (fun k => 3 * k ^ 2 + 3 * m * (m + 1) / 2 ≤ 6),
      (-1) ^ (m + k) * (2 * m + 1 : ℤ) * P (6 - 3 * k ^ 2 - 3 * m * (m + 1) / 2)) at h
  have ht : (Finset.range 7).filter (fun m => 3 * m * (m + 1) / 2 ≤ 6) = {0, 1} := by
    decide
  have hm : ∀ m ∈ Finset.range 7, (Finset.Icc 1 6).filter
      (fun k => 3 * k ^ 2 + 3 * m * (m + 1) / 2 ≤ 6) =
      if m ≤ 1 then {1} else ∅ := by decide
  have h0 : P 0 = 1 := by
    simp [P, coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (k := 2) (by decide)]
  let term (m k : ℕ) : ℤ :=
    (-1) ^ (m + k) * (2 * m + 1 : ℤ) * P (6 - 3 * k ^ 2 - 3 * m * (m + 1) / 2)
  have he : (∑ m ∈ Finset.range 7, ∑ k ∈ (Finset.Icc 1 6).filter
        (fun k => 3 * k ^ 2 + 3 * m * (m + 1) / 2 ≤ 6), term m k) =
      ∑ m ∈ Finset.range 7, ∑ k ∈ (if m ≤ 1 then {1} else ∅), term m k :=
    Finset.sum_congr rfl fun m hm' => by rw [hm m hm']
  calc
    coeff 38 mockThetaLambda = _ := h
    _ = _ := by
      change _ + 6 * (∑ m ∈ Finset.range 7, ∑ k ∈ (Finset.Icc 1 6).filter
        (fun k => 3 * k ^ 2 + 3 * m * (m + 1) / 2 ≤ 6), term m k) = _
      rw [ht, he]
      norm_num [term, Finset.sum_range_succ, h0]
      ring

end MathlibExtTest.NumberTheory
