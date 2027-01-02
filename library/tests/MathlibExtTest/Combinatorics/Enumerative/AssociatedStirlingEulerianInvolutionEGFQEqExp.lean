/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionEGFQEqExp

/-!
# Tests for the involution generating function

At `x = 2` and `q = 3` the series is `exp (3u + 3u^2)`; check its coefficients at `u^0`,
`u^1`, `u^2` and `u^3`. The involutions of two points are the identity (weight `3^2`) and the
transposition (weight `2 * 3`), and those of three points are the identity (weight `3^3`) and
three transpositions (weight `2 * 3^2` each), giving `15/2` and `81/6`. Also check that at
`x = 0` only the identity survives, and instantiate the identity over a polynomial ring.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionEGFQEqExp

open MetaMathlibExt PowerSeries

private theorem concrete_series :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 3 =
      subst (X * (C (3 : ℚ) + C 3 * X)) (exp ℚ) := by
  rw [involutionEGF_q_eq_exp]
  congr 1
  norm_num
  ring

private theorem coeff_subst_exp_X_mul (g : PowerSeries ℚ) (n : ℕ) :
    coeff n (subst (X * g) (exp ℚ)) =
      ∑ d ∈ Finset.range (n + 1), (d.factorial : ℚ)⁻¹ * coeff n ((X * g) ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' (by simp)),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · simp [coeff_exp, smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply hd
    rw [mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]

example : coeff 0 (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 3) = 1 := by
  rw [concrete_series, coeff_subst_exp_X_mul]
  simp

example : coeff 1 (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 3) = 3 := by
  rw [concrete_series, coeff_subst_exp_X_mul]
  simp [Finset.sum_range_succ, mul_pow, coeff_X_pow_mul']

example :
    coeff 2 (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 3) = 15 / 2 := by
  rw [concrete_series, coeff_subst_exp_X_mul]
  simp [Finset.sum_range_succ, mul_pow, coeff_X_pow_mul', coeff_C]
  norm_num

example :
    coeff 3 (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 3) = 81 / 6 := by
  rw [concrete_series, coeff_subst_exp_X_mul]
  simp [Finset.sum_range_succ, mul_pow, coeff_C, coeff_X, pow_two, coeff_mul,
    Finset.antidiagonal, Nat.factorial]
  norm_num

/-- At `x = 0` only the identity contributes, so the series is `exp (q u)`. -/
example (q : ℚ) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (0 : ℚ) q = rescale q (exp ℚ) := by
  rw [involutionEGF_q_eq_exp, rescale_eq_subst, smul_eq_C_mul]
  simp

/-- The identity over the polynomial ring `ℚ[x]`, with `x` the indeterminate. -/
example (q : Polynomial ℚ) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) Polynomial.X q =
      subst (C q * (X + C ((2 : ℚ)⁻¹ • Polynomial.X) * X ^ 2)) (exp (Polynomial ℚ)) :=
  involutionEGF_q_eq_exp Polynomial.X q

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionEGFQEqExp
