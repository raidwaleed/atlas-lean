/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DowkerHalfSumComplete
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MathlibExtTest.NumberTheory.DowkerHalfSumComplete

open MetaMathlibExt

/-- Positive test for `watson_cos_sum_almost_asymptotic` at `n = 2, ν = 1, N = 2`:
`watsonCosSum 2 1 = -1` lies strictly between the 1-term and 2-term partial sums. -/
example :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (-1 : ℝ) =
        -(4 / Real.pi) * Real.log 2 +
          2 * watsonExpansionTerm 1 2 1 +
          2 * r * watsonExpansionTerm 2 2 1 := by
  obtain ⟨r, hr0, hr1, heq⟩ :=
    watson_cos_sum_almost_asymptotic 2 1 2 le_rfl le_rfl le_rfl (by omega)
  refine ⟨r, hr0, hr1, ?_⟩
  rw [watsonCosSum_two_one] at heq
  simp only [Nat.cast_ofNat, Nat.cast_one, Real.sin_pi_div_two, mul_one,
    Finset.Icc_self, Finset.sum_singleton] at heq
  linarith [heq]

/-- Positive test for `watson_alternating_complete_asymptotic` at `N = 2`, instantiated at `n = 2`
where `watsonAlternatingCosecantSum 2 = 1`. -/
example :
    ∃ K : ℝ, 0 ≤ K ∧
      |(1 : ℝ) - watsonAlternatingMain 2 2| ≤ K / (2 : ℝ) ^ 3 := by
  obtain ⟨K, hK0, hK⟩ := watson_alternating_complete_asymptotic 2 le_rfl
  refine ⟨K, hK0, ?_⟩
  have h2 := hK 2 ⟨1, rfl⟩ le_rfl
  simpa [watsonAlternatingCosecantSum_two] using h2

/-- Negative boundary test for `watson_alternating_complete_asymptotic`: when `Even n` is dropped,
at odd `n = 3` (with `2 ≤ 3` and `N = 2`), `watsonAlternatingCosecantSum 3 = 0`, whereas
`watsonAlternatingMain 2 3 > 0`, so `watsonAlternatingCosecantSum 3 ≠ watsonAlternatingMain 2 3`
and `|C_n - M_2(n)|` grows linearly in `n` rather than `O(n^(-3))`. -/
example :
    ¬ (∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n →
      |watsonAlternatingCosecantSum n - watsonAlternatingMain 2 n| ≤
        K / (n : ℝ) ^ 3) := by
  rintro ⟨K, hK0, hK⟩
  -- For odd `n = 2 * m + 1 ≥ 3`, `C_n = 0` while `M_2(n) ≥ 2 * n * log 2 / π`.
  have hM_ge : ∀ m : ℕ, 1 ≤ m →
      2 * ((2 * m + 1 : ℕ) : ℝ) * Real.log 2 / Real.pi ≤
        watsonAlternatingMain 2 (2 * m + 1) := by
    intro m hm
    unfold watsonAlternatingMain
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton]
    have hterm : 0 ≤ 2 * ((-1 : ℝ) ^ (1 + 1) * ((2 : ℝ) ^ (2 * 1 - 1) - 1) *
        ((2 : ℝ) ^ (2 * 1) - 1) * Real.pi ^ (2 * 1 - 1) *
        (((bernoulli (2 * 1) : ℚ) : ℝ) ^ 2) /
      ((1 : ℝ) * (Nat.factorial (2 * 1) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ (2 * 1 - 1))) := by
      have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      norm_num
      positivity
    linarith
  -- Choose `m` large enough that `2 * (2 * m + 1) * log 2 / π > K`.
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : 0 < 2 * Real.log 2 / Real.pi := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (K / (2 * Real.log 2 / Real.pi) + 1)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) ≤ K / (2 * Real.log 2 / Real.pi) := div_nonneg hK0 hcoeff.le
    have : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this.le
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hbound := hK (2 * m + 1) (by omega)
  rw [watson_alternating_odd_zero (2 * m + 1) hodd, zero_sub, abs_neg] at hbound
  have hMpos : 0 < watsonAlternatingMain 2 (2 * m + 1) := by
    have h1 := hM_ge m hm1
    have h2 : 0 < 2 * ((2 * m + 1 : ℕ) : ℝ) * Real.log 2 / Real.pi := by positivity
    linarith
  rw [abs_of_pos hMpos] at hbound
  have h1 : K / ((2 * m + 1 : ℕ) : ℝ) ^ 3 ≤ K := by
    have hge1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m + 1 by omega)
      exact one_le_pow₀ this
    exact div_le_self hK0 hge1
  have h2 : K < 2 * ((2 * m + 1 : ℕ) : ℝ) * Real.log 2 / Real.pi := by
    have h3 : K < (m : ℝ) * (2 * Real.log 2 / Real.pi) := by
      have := (div_lt_iff₀ hcoeff).mp (show K / (2 * Real.log 2 / Real.pi) < (m : ℝ) by linarith)
      linarith
    have h4 : (m : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h5 : (m : ℝ) * (2 * Real.log 2 / Real.pi) <
        ((2 * m + 1 : ℕ) : ℝ) * (2 * Real.log 2 / Real.pi) :=
      mul_lt_mul_of_pos_right h4 hcoeff
    have h6 : ((2 * m + 1 : ℕ) : ℝ) * (2 * Real.log 2 / Real.pi) =
        2 * ((2 * m + 1 : ℕ) : ℝ) * Real.log 2 / Real.pi := by ring
    linarith
  linarith [hM_ge m hm1]

end MathlibExtTest.NumberTheory.DowkerHalfSumComplete
