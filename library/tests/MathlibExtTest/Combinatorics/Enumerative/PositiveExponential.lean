/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.PositiveExponential
import Mathlib.Tactic.NormNum

/-!
# Eventual positivity for `exp(X² + X³)` and the support gcd of `X²`
-/

open PowerSeries MathlibExt.Combinatorics

-- The coefficients of the formal exponential of X² + X³ are eventually strictly positive.
example : ∃ N : ℕ, ∀ n ≥ N, 0 < coeff n (MvPowerSeries.expOfConstantCoeffZero
    ((X : PowerSeries ℝ) ^ 2 + X ^ 3) (by
      change PowerSeries.constantCoeff ((X : PowerSeries ℝ) ^ 2 + X ^ 3) = 0
      simp)) := by
  apply exp_eventually_positive
  · intro j
    rw [map_add, coeff_X_pow, coeff_X_pow]
    split_ifs <;> norm_num
  · let S := {j : ℕ | 0 < j ∧ 0 < coeff j ((X : PowerSeries ℝ) ^ 2 + X ^ 3)}
    have h₂ : Nat.setGcd S ∣ 2 := Nat.setGcd_dvd_of_mem (by norm_num [S, coeff_X_pow])
    have h₃ : Nat.setGcd S ∣ 3 := Nat.setGcd_dvd_of_mem (by norm_num [S, coeff_X_pow])
    exact Nat.dvd_one.mp (show Nat.setGcd S ∣ 3 - 2 from Nat.dvd_sub h₃ h₂)

-- The positive support of X² does not have gcd one.
example : Nat.setGcd {j : ℕ | 0 < j ∧ 0 < coeff j ((X : PowerSeries ℝ) ^ 2)} ≠ 1 := by
  intro h
  have hd : 2 ∣ Nat.setGcd {j : ℕ | 0 < j ∧ 0 < coeff j ((X : PowerSeries ℝ) ^ 2)} := by
    rw [Nat.dvd_setGcd_iff]
    intro j hj
    by_cases he : j = 2
    · rw [he]
    · simp [coeff_X_pow, he] at hj
  rw [h] at hd
  exact (by decide : ¬2 ∣ 1) hd
