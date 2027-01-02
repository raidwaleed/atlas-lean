/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.CompleteEllipticKLogLowerBound
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the logarithmic lower bound for the complete elliptic integral

* For the modulus `k` with `k ^ 2 = 3 / 4`, where `k' = 1 / 2`, the integral is at least `log 8`.
* The hypothesis `k < 1` cannot be dropped: for `k = 1` the integrand is not integrable, so the
  left-hand side of the bound is `0` in Lean.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.SpecialFunctions.CompleteEllipticKLogLowerBound

open Real MathlibExt.Analysis.SpecialFunctions
open scoped Topology

example : log 8 ≤ ∫ φ in (0 : ℝ)..(π / 2), 1 / √(1 - 3 / 4 * sin φ ^ 2) := by
  have hk : (√3 / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, sq_sqrt (by norm_num)]
    norm_num
  have h := log_four_le_completeEllipticK_add_log (k := √3 / 2) (by positivity) (by
    rw [div_lt_one two_pos, sqrt_lt' two_pos]
    norm_num)
  rw [hk, show √(1 - 3 / 4 : ℝ) = 1 / 2 by rw [sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num] at h
  have h₁ : log 8 = log 4 - log (1 / 2) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  linarith

example : ¬ log 4 ≤ (∫ φ in (0 : ℝ)..(π / 2), 1 / √(1 - 1 ^ 2 * sin φ ^ 2)) +
    log √(1 - 1 ^ 2) := by
  have hni : ¬ IntervalIntegrable (fun φ : ℝ => 1 / √(1 - 1 ^ 2 * sin φ ^ 2))
      MeasureTheory.volume 0 (π / 2) := by
    refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := π / 2) ?_
      (by positivity) Set.right_mem_uIcc
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hc : ∀ᶠ φ in 𝓝[≠] (π / 2), cos φ ≠ 0 :=
      (hasDerivAt_cos (π / 2)).eventually_ne (by simp)
    filter_upwards [hc] with φ hφ
    have h₁ : |cos φ| ≤ |φ - π / 2| := by
      rw [← sin_pi_div_two_sub, abs_sub_comm]
      exact abs_sin_le_abs
    rw [one_mul, one_pow, one_mul, ← cos_sq', sqrt_sq_eq_abs, one_div, norm_inv, norm_inv,
      norm_eq_abs, norm_eq_abs, abs_abs]
    exact inv_anti₀ (abs_pos.2 hφ) h₁
  rw [intervalIntegral.integral_undef hni]
  simp only [one_pow, sub_self, sqrt_zero, log_zero, add_zero, not_le]
  exact log_pos (by norm_num)

end MathlibExtTest.Analysis.SpecialFunctions.CompleteEllipticKLogLowerBound
