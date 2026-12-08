/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CatalanSubstInvComplete
import Mathlib.Tactic.NormNum

namespace MathlibExt.Combinatorics.CatalanSubstInvCompleteTest

open PowerSeries
open MathlibExt.Combinatorics.CatalanSubstInvWanted.Combinatorics

/-- Positive test at `n = 3`: `coeff 4 (substInv (X - X²)) = C₃ = 5`. -/
example :
    haveI : Invertible (coeff 1 ((X : ℚ⟦X⟧) - X ^ 2)) := by
      simp only [map_sub, coeff_one_X, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, sub_zero]
      exact invertibleOne
    coeff 4 (substInv ((X : ℚ⟦X⟧) - X ^ 2)) = 5 := by
  let : Invertible (coeff 1 ((X : ℚ⟦X⟧) - X ^ 2)) := by
    simp only [map_sub, coeff_one_X, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, sub_zero]
    exact invertibleOne
  rw [substInv_X_sub_X_sq_eq_catalan 3]
  norm_num [Nat.choose]

/-- Positive test at `n = 4`: `coeff 5 (substInv (X - X²)) = C₄ = 14`. -/
example :
    haveI : Invertible (coeff 1 ((X : ℚ⟦X⟧) - X ^ 2)) := by
      simp only [map_sub, coeff_one_X, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, sub_zero]
      exact invertibleOne
    coeff 5 (substInv ((X : ℚ⟦X⟧) - X ^ 2)) = 14 := by
  let : Invertible (coeff 1 ((X : ℚ⟦X⟧) - X ^ 2)) := by
    simp only [map_sub, coeff_one_X, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, sub_zero]
    exact invertibleOne
  rw [substInv_X_sub_X_sq_eq_catalan 4]
  norm_num [Nat.choose]

/-- Genuine negative boundary test: flipping the sign from `X - X²` to `X + X²` yields
`coeff 2 (substInv (X + X²)) = -1 ≠ 1 = C₁`. -/
example :
    haveI : Invertible (coeff 1 ((X : ℚ⟦X⟧) + X ^ 2)) := by
      simp only [map_add, coeff_one_X, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, add_zero]
      exact invertibleOne
    coeff 2 (substInv ((X : ℚ⟦X⟧) + X ^ 2)) ≠ (Nat.choose (2 * 1) 1 : ℚ) / (↑(1 : ℕ) + 1) := by
  let : Invertible (coeff 1 ((X : ℚ⟦X⟧) + X ^ 2)) := by
    simp only [map_add, coeff_one_X, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, add_zero]
    exact invertibleOne
  let P : ℚ⟦X⟧ := X + X ^ 2
  let g : ℚ⟦X⟧ := substInv P
  have hP0 : constantCoeff P = 0 := by simp [P]
  have hg_has : HasSubst g := HasSubst.substInv P
  have hg_eq : g + g ^ 2 = X := by
    have h1 : P.subst g = g + g ^ 2 := by
      simp [P, subst_add hg_has, subst_X hg_has, subst_pow hg_has]
    exact h1.symm.trans (subst_substInv_right P hP0)
  have hg0 : coeff 0 g = 0 := by
    rw [coeff_zero_eq_constantCoeff]
    exact constantCoeff_substInv P
  have hg1 : coeff 1 g = 1 := by
    have hc := congrArg (coeff 1) hg_eq
    rw [map_add, coeff_one_X, sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ] at hc
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hg0, zero_mul, mul_zero,
      add_zero] at hc
    exact hc
  have hg2 : coeff 2 g = -1 := by
    have hc := congrArg (coeff 2) hg_eq
    have hX0 : coeff 2 (X : ℚ⟦X⟧) = 0 := by
      rw [coeff_X]
      exact ite_eq_right_iff.mpr fun h => by omega
    rw [map_add, hX0, sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hc
    simp only [hg0, hg1, zero_mul, mul_zero, add_zero, zero_add, mul_one] at hc
    linarith
  change coeff 2 g ≠ _
  rw [hg2]
  norm_num [Nat.choose]

end MathlibExt.Combinatorics.CatalanSubstInvCompleteTest
