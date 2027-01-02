/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ChebyshevClenshaw
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Approximation.ChebyshevClenshaw

open Finset Polynomial Polynomial.Chebyshev

/-- The recurrence for `a = (1, 2, 3)` and `x = 2`: `b_3 = b_4 = 0`, `b_2 = 3`,
`b_1 = 2 + 2 · 2 · 3 = 14` and `b_0 = 1 + 2 · 2 · 14 - 3 = 54`. -/
private theorem clenshawB_example :
    clenshawB (fun k => ((k : ℤ) + 1)) 2 2 0 = 54 ∧
      clenshawB (fun k => ((k : ℤ) + 1)) 2 2 1 = 14 := by
  have h4 : clenshawB (fun k => ((k : ℤ) + 1)) 2 2 4 = 0 := by
    rw [clenshawB.eq_def]; simp
  have h3 : clenshawB (fun k => ((k : ℤ) + 1)) 2 2 3 = 0 := by
    rw [clenshawB.eq_def]; simp
  have h2 : clenshawB (fun k => ((k : ℤ) + 1)) 2 2 2 = 3 := by
    rw [clenshawB.eq_def]; simp [h3, h4]
  have h1 : clenshawB (fun k => ((k : ℤ) + 1)) 2 2 1 = 14 := by
    rw [clenshawB.eq_def]; simp [h2, h3]
  have h0 : clenshawB (fun k => ((k : ℤ) + 1)) 2 2 0 = 54 := by
    rw [clenshawB.eq_def]; simp [h1, h2]
  exact ⟨h0, h1⟩

/-- The theorem applied: `1 · T_0(2) + 2 · T_1(2) + 3 · T_2(2) = b_0 - 2 b_1 = 54 - 28 = 26`. -/
example : ∑ k ∈ range 3, ((k : ℤ) + 1) * (T ℤ k).eval 2 = 26 := by
  rw [sum_mul_eval_T_eq_clenshaw, clenshawB_example.1, clenshawB_example.2]
  norm_num

/-- The direct evaluation agrees: `T_0(2) = 1`, `T_1(2) = 2`, `T_2(2) = 7`. -/
example : ∑ k ∈ range 3, ((k : ℤ) + 1) * (T ℤ k).eval 2 = 26 := by
  simp [sum_range_succ, T_two]

/-- The degenerate case `n = 0`: the sum is `a_0`, and so is `b_0 - x b_1`. -/
example (a : ℕ → ℚ) (x : ℚ) : clenshawB a 0 x 0 - x * clenshawB a 0 x 1 = a 0 := by
  rw [← sum_mul_eval_T_eq_clenshaw]
  simp

/-- The polynomial form, for rational coefficients. -/
example (a : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range (n + 1), a k • T ℚ k =
      clenshawB (fun k => Polynomial.C (a k)) n X 0 -
        X * clenshawB (fun k => Polynomial.C (a k)) n X 1 :=
  sum_smul_T_eq_clenshaw a n

end MathlibExtTest.Analysis.Approximation.ChebyshevClenshaw
