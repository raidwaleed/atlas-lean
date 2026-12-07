/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TwoPascalTriangleComplete
import Mathlib.Algebra.Field.ZMod

open PowerSeries

namespace MetaMathlibExt

-- Positive nonzero test for `implicit_riordan_sum_inverse` over `ℚ`:
-- With `f = 1`, `ψ = 1 + X`, `g = 1`, `b = 1 + 2*X + 3*X^2`, `n = 2`, the sum recovers
-- `coeff 2 b = 3`.
example :
    let f : PowerSeries ℚ := 1
    let ψ : PowerSeries ℚ := 1 + X
    let g : PowerSeries ℚ := 1
    let b : PowerSeries ℚ := 1 + 2 * X + 3 * X ^ 2
    let h := X * g
    let a : ℕ → ℚ := fun m => coeff m (f * ψ ^ m * b.subst h)
    (3 : ℚ) = ∑ k ∈ Finset.range 3,
      coeff (2 - k) ((ψ - X * derivative ψ) * derivative h * (f * ψ ^ (k + 1))⁻¹ *
        g⁻¹ ^ 3) * a k := by
  intro f ψ g b h a
  have hinv := implicit_riordan_sum_inverse f ψ g b (by simp [f]) (by simp [ψ]) (by simp [g]) 2
  have hb : coeff 2 b = (3 : ℚ) := by
    simp [b, coeff_X, coeff_X_pow]
  rw [← hb]
  exact hinv

-- Positive nonzero test for `implicit_riordan_sum_inverse` in characteristic 2 (`ZMod 2`):
-- With `f = 1`, `ψ = 1 + X`, `g = 1 + X`, `b = X^2`, `n = 2`, the sum recovers `coeff 2 b = 1`.
example :
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let f : PowerSeries (ZMod 2) := 1
    let ψ : PowerSeries (ZMod 2) := 1 + X
    let g : PowerSeries (ZMod 2) := 1 + X
    let b : PowerSeries (ZMod 2) := X ^ 2
    let h := X * g
    let a : ℕ → ZMod 2 := fun m => coeff m (f * ψ ^ m * b.subst h)
    (1 : ZMod 2) = ∑ k ∈ Finset.range 3,
      coeff (2 - k) ((ψ - X * derivative ψ) * derivative h * (f * ψ ^ (k + 1))⁻¹ *
        g⁻¹ ^ 3) * a k := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro f ψ g b h a
  have hinv := implicit_riordan_sum_inverse f ψ g b (by simp [f]) (by simp [ψ]) (by simp [g]) 2
  have hb : coeff 2 b = (1 : ZMod 2) := by simp [b]
  rw [← hb]
  exact hinv

-- Positive nonzero test for `trinomialCoefficient_eq_coeff_sqrt`:
-- With `n = 1`, `a = 1`, `b = 2`, `k = 1`, `coeff 3 (S⁻¹ * (1 - X - S)) = 2 * T(2, 3) = 4`.
example (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hS0 : constantCoeff S = 1) :
    coeff 3 (S⁻¹ * (1 - X - S)) = 4 := by
  have h := trinomialCoefficient_eq_coeff_sqrt 1 1 2 1 (by decide) S hS hS0
  have htri : trinomialCoefficient 2 3 = 2 := by
    change ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 2).coeff 3 = 2
    rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 2 =
      1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 by
      ring]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  norm_num [htri] at h
  exact h.symm

-- Positive nonzero test for `trinomialCoefficient_eq_coeff_alpha_mul_beta_pow`:
-- With `n = 2`, `k = 2`, `coeff 4 (α * β ^ 2) = T(2, 2) = 3`.
example (S Q : PowerSeries ℚ) (hS : S ^ 2 = 4 - 3 * X ^ 2) (hS0 : constantCoeff S = 2)
    (hQ : 2 * Q ^ 2 = 2 - X ^ 2 - X * S) (hQ0 : constantCoeff Q = 1) :
    let α := -2 * (2 * Q + X ^ 2 * S - X) * (Q * (3 * X ^ 4 + 2 * X * S - X ^ 2 - 4))⁻¹
    let β := X * (X + S) * (2 * (1 - X ^ 2))⁻¹
    coeff 4 (α * β ^ 2) = 3 := by
  intro α β
  have h := trinomialCoefficient_eq_coeff_alpha_mul_beta_pow S Q hS hS0 hQ hQ0 2 2
  have htri : trinomialCoefficient 2 2 = 3 := by
    change ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 2).coeff 2 = 3
    rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 2 =
      1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 by
      ring]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rw [← h, htri]
  norm_num

-- Negative boundary test for `trinomialCoefficient_eq_coeff_sqrt`:
-- Dropping `hab : 2 * a ≤ b` (`n = 1, a = 1, b = 0, k = 1`) breaks the identity:
-- the LHS is `2^0 * T(2, 1) = 2`, whereas the RHS is `coeff 1 (S⁻¹) = 1`.
example (S : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hS0 : constantCoeff S = 1) :
    2 ^ ((0 - 1) * 1) * (trinomialCoefficient (1 + 1 * 1) (1 + 0 * 1) : ℚ) ≠
      coeff (1 + 0 * 1) (S⁻¹ * (1 - X - S) ^ ((0 - 1) * 1)) := by
  have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have hS1 : coeff 1 S = -1 := by
    have h1 := congrArg (coeff 1) hS
    rw [pow_two, coeff_mul, hanti] at h1
    simp only [Finset.sum_insert (by decide : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_singleton, coeff_zero_eq_constantCoeff, hS0, one_mul, mul_one, map_sub,
      coeff_one] at h1
    norm_num at h1
    linarith
  have hSinv1 : coeff 1 S⁻¹ = 1 := by
    have h1 := congrArg (coeff 1) (PowerSeries.mul_inv_cancel S (by simp [hS0]))
    rw [coeff_mul, hanti] at h1
    have h0 : constantCoeff S⁻¹ = 1 := by simp [hS0]
    simp only [Finset.sum_insert (by decide : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_singleton, coeff_zero_eq_constantCoeff, hS0, h0, one_mul, mul_one,
      coeff_one] at h1
    norm_num at h1
    linarith
  have htri : trinomialCoefficient 2 1 = 2 := by
    change ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 2).coeff 1 = 2
    rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 2 =
      1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 by
      ring]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  simp only [Nat.zero_sub, pow_zero, one_mul, add_zero, mul_one, htri, hSinv1]
  norm_num

end MetaMathlibExt
