/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryRoot
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionIrreducibleComplete

open Polynomial
open MetaMathlibExt

namespace ArithmeticProgressionIrreducibleCompleteTest

/-! ### Positive tests for all 4 promoted theorems -/

example :
    ∃ lam : ℝ, 0 < lam ∧ ⌊(2 : ℝ) * lam ^ 2⌋ = 3 := by
  obtain ⟨⟨lam, ⟨hlam, hG⟩, _⟩, _⟩ :=
    arithProgPoly_eq3_existsUnique_pos (m := 3) (a := 2) (d := 1)
      (by decide) (by decide) (by decide)
  have hfl := arithProgPoly_floor_lam_pow_eq_of_eight (m := 3) (a := 2) (d := 1)
    (by decide) (by decide) (by decide) (by decide) lam hlam hG 2 (by decide) (by decide)
  exact ⟨lam, hlam, by norm_num at hfl ⊢; exact hfl⟩

example :
    Irreducible (∑ i ∈ Finset.range 4, C ((2 : ℤ) + i * (1 : ℕ)) * X ^ (3 - i)) :=
  arithProgPoly_irreducible (m := 3) (a := 2) (d := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example :
    ¬ ∃ g h : ℤ[X], g.natDegree = 2 ∧ h.natDegree = 2 ∧
      ∑ i ∈ Finset.range 5, C ((3 : ℤ) + i * (2 : ℕ)) * X ^ (4 - i) = g * h :=
  arithProgPoly_four_not_mul_quadratics (a := 3) (d := 2)
    (by decide) (by decide) (by decide)

example :
    (∃ a : ℕ, 0 < a ∧ Nat.Coprime a 7 ∧
      ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * (7 : ℕ)) * X ^ (2 - i))) ∧
    {a : ℕ | 0 < a ∧ Nat.Coprime a 7 ∧
      ¬ Irreducible (∑ i ∈ Finset.range 3,
        C ((a : ℤ) + i * (7 : ℕ)) * X ^ (2 - i))}.ncard = 1 := by
  have h7 : ∀ p ∈ (7 : ℕ).primeFactors, p % 3 = 1 := by
    intro p hp
    have hpeq : p = 7 := by
      have := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact (Nat.prime_dvd_prime_iff_eq this (by decide)).mp hdvd
    subst hpeq; decide
  have hcard : (7 : ℕ).primeFactors.card = 1 := by
    rw [Nat.Prime.primeFactors (by decide : Nat.Prime 7), Finset.card_singleton]
  have h := arithProgPoly_two_reducible_iff (d := 7) (by decide)
  exact ⟨h.1.mpr h7, by rw [h.2 h7, hcard]; norm_num⟩

example :
    ¬ ∃ a : ℕ, 0 < a ∧ Nat.Coprime a 6 ∧
      ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * (6 : ℕ)) * X ^ (2 - i)) := by
  have h := (arithProgPoly_two_reducible_iff (d := 6) (by decide)).1
  intro hex
  have h2 := h.mp hex 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩)
  norm_num at h2

/-! ### Genuine negative boundary tests -/

-- Dropping `m ^ 2 * d ^ 2 < 8 * a` in `arithProgPoly_irreducible`:
-- For `m = 2, a = 1, d = 7`, `x^2 + 8x + 15 = (x + 3)(x + 5)` is reducible in `ℤ[X]`.
example :
    ¬ Irreducible (∑ i ∈ Finset.range 3, C ((1 : ℤ) + i * (7 : ℕ)) * X ^ (2 - i)) := by
  have hfac : (∑ i ∈ Finset.range 3, C ((1 : ℤ) + i * (7 : ℕ)) * X ^ (2 - i)) =
      (X + C 3) * (X + C 5) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.sub_zero, Nat.cast_one, one_mul, Nat.reduceSub, pow_one,
      Nat.cast_ofNat, Nat.sub_self, pow_zero, mul_one, map_add, map_mul, map_ofNat,
      map_zero, map_one]
    ring
  intro hirr
  rcases hirr.isUnit_or_isUnit hfac with h1 | h2
  · have hdeg : (X + C (3 : ℤ)).natDegree = 1 := natDegree_X_add_C 3
    have h0 := natDegree_eq_zero_of_isUnit h1
    omega
  · have hdeg : (X + C (5 : ℤ)).natDegree = 1 := natDegree_X_add_C 5
    have h0 := natDegree_eq_zero_of_isUnit h2
    omega

-- Dropping `Nat.Coprime a d` in `arithProgPoly_irreducible`:
-- For `m = 2, a = 4, d = 2`, `m^2 * d^2 = 16 < 32 = 8 * a`, yet `4x^2 + 6x + 8` is reducible.
example :
    ¬ Irreducible (∑ i ∈ Finset.range 3, C ((4 : ℤ) + i * (2 : ℕ)) * X ^ (2 - i)) := by
  have hfac : (∑ i ∈ Finset.range 3, C ((4 : ℤ) + i * (2 : ℕ)) * X ^ (2 - i)) =
      C 2 * (C 2 * X ^ 2 + C 3 * X + C 4) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.sub_zero, Nat.cast_one, Nat.reduceSub, pow_one, Nat.cast_ofNat,
      Nat.sub_self, pow_zero, mul_one, map_add, map_mul, map_ofNat, map_zero, map_one]
    ring
  intro hirr
  rcases hirr.isUnit_or_isUnit hfac with h1 | h2
  · have h2u : IsUnit (2 : ℤ) := isUnit_C.mp h1
    have h2abs := Int.isUnit_iff.mp h2u
    omega
  · have hdeg : (C (2 : ℤ) * X ^ 2 + C 3 * X + C 4).natDegree = 2 := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · have hlin : (C (3 : ℤ) * X).natDegree ≤ 1 := by
          simpa only [pow_one] using natDegree_C_mul_X_pow_le (3 : ℤ) 1
        have hconst : (C (4 : ℤ)).natDegree ≤ 2 := by rw [natDegree_C]; exact Nat.zero_le 2
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le (natDegree_C_mul_X_pow_le _ _) (hlin.trans (by decide)))) hconst)
      · simp [coeff_X_pow, coeff_X]
    have h0 := natDegree_eq_zero_of_isUnit h2
    omega

-- Dropping `2 ≤ d` in `arithProgPoly_two_reducible_iff`:
-- For `d = 1`, `∀ p ∈ (1 : ℕ).primeFactors, p % 3 = 1` holds vacuously, yet `A_2(a, 1)` is
-- irreducible for every `a ≥ 1` (so the equivalence fails at `d = 1`).
example :
    (∀ p ∈ (1 : ℕ).primeFactors, p % 3 = 1) ∧
    ¬ ∃ a : ℕ, 0 < a ∧ Nat.Coprime a 1 ∧
      ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * (1 : ℕ)) * X ^ (2 - i)) := by
  refine ⟨by simp, ?_⟩
  rintro ⟨a, ha, hcop, hred⟩
  exact hred (arithProgPoly_irreducible (m := 2) (a := a) (d := 1)
    (by decide) ha (by decide) hcop (by omega))

end ArithmeticProgressionIrreducibleCompleteTest
