/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.DirichletCharacter.Basic
import MathlibExt.NumberTheory.CotangentPowerSumsComplete

/-!
# Tests for `MathlibExt.NumberTheory.CotangentPowerSumsComplete`

Positive nonzero tests for both the odd and even cases of Girstmair's cotangent power sum theorem,
plus a genuinely checked negative boundary test showing the odd-case formula fails when the parity
hypothesis `χ (-1) = -1` is violated.
-/

namespace MetaMathlibExt.Test

open MetaMathlibExt

private lemma cot_pi_div_four : Real.cot (Real.pi / 4) = 1 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact div_self (by positivity)

private lemma cot_three_pi_div_four : Real.cot (Real.pi * 3 / 4) = -1 := by
  have h : Real.pi * 3 / 4 = Real.pi - Real.pi / 4 := by ring
  rw [h, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four, neg_div, div_self (by positivity)]

private lemma filter_coprime_four :
    (Finset.Icc 1 4).filter (fun k => Nat.Coprime k 4) = {1, 3} := by
  decide

private def chi4Val (x : ZMod 4) : ℤ :=
  if x = 1 then 1 else if x = 3 then -1 else 0

/-- The unique odd Dirichlet character modulo `4` (`χ₄(1) = 1`, `χ₄(3) = -1`). -/
private def chi4 : DirichletCharacter ℂ 4 where
  toFun x := (chi4Val x : ℂ)
  map_one' := by
    have h : chi4Val 1 = 1 := by decide
    simp [h]
  map_mul' a b := by
    have h : chi4Val (a * b) = chi4Val a * chi4Val b := by
      fin_cases a <;> fin_cases b <;> decide
    exact_mod_cast h
  map_nonunit' a ha := by
    fin_cases a
    · exact_mod_cast (by decide : chi4Val 0 = 0)
    · exfalso; exact ha isUnit_one
    · exact_mod_cast (by decide : chi4Val 2 = 0)
    · exfalso
      have h : IsUnit (3 : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
      exact ha h

private lemma chi4_three : chi4 (3 : ZMod 4) = -1 := by
  have h : chi4Val 3 = -1 := by decide
  change (chi4Val 3 : ℂ) = -1
  simp [h]

private lemma chi4_neg_one : chi4 (-1 : ZMod 4) = -1 := by
  have h : (-1 : ZMod 4) = (3 : ZMod 4) := by decide
  rw [h]
  exact chi4_three

/-- Positive nonzero test for `sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_odd`
at `n = 4`, `r = 1`, `χ = chi4`, where the LHS equals `2 * I ≠ 0`. -/
example :
    let lhs := ∑ k ∈ (Finset.Icc 1 4).filter (fun k => Nat.Coprime k 4),
      starRingEnd ℂ (chi4 k) * (Complex.I * Real.cot (Real.pi * k / 4)) ^ 1
    lhs =
      (∑ k ∈ Finset.Icc 1 chi4.conductor, starRingEnd ℂ (chi4.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * k / chi4.conductor)) *
        -∑ j ∈ (Finset.Icc 1 1).filter Odd,
          (cotangentPowerCoeff 1 j : ℂ) * (2 * 4 : ℂ) ^ j / (j * (chi4.conductor : ℂ) ^ j) *
            (∏ p ∈ (4 : ℕ).primeFactors,
              (1 - starRingEnd ℂ (chi4.primitiveCharacter p) / (p : ℂ) ^ j)) *
            ((chi4.conductor : ℂ) ^ (j - 1) * ∑ k ∈ Finset.Icc 1 chi4.conductor,
              (((Polynomial.bernoulli j).eval ((k : ℚ) / chi4.conductor) : ℚ) : ℂ) *
                chi4.primitiveCharacter k) ∧
    lhs = 2 * Complex.I ∧
    lhs ≠ 0 := by
  have hlhs : ∑ k ∈ (Finset.Icc 1 4).filter (fun k => Nat.Coprime k 4),
      starRingEnd ℂ (chi4 k) * (Complex.I * Real.cot (Real.pi * k / 4)) ^ 1 = 2 * Complex.I := by
    rw [filter_coprime_four]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), pow_one, Nat.cast_one, mul_one,
      Nat.cast_ofNat, cot_pi_div_four, cot_three_pi_div_four, chi4_three,
      map_one, map_neg, one_mul, Complex.ofReal_one, Complex.ofReal_neg]
    ring
  refine ⟨?_, hlhs, ?_⟩
  · exact sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_odd
      (by norm_num) (by decide) chi4 chi4_neg_one
  · rw [hlhs]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero

open Classical in
/-- Positive nonzero test for `sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_even`
at `n = 4`, `r = 2`, `χ = 1`, where the LHS equals `-2 ≠ 0`. -/
example :
    let χ : DirichletCharacter ℂ 4 := 1
    let lhs := ∑ k ∈ (Finset.Icc 1 4).filter (fun k => Nat.Coprime k 4),
      starRingEnd ℂ (χ k) * (Complex.I * Real.cot (Real.pi * k / 4)) ^ 2
    lhs =
      (∑ k ∈ Finset.Icc 1 χ.conductor, starRingEnd ℂ (χ.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * k / χ.conductor)) *
        ((if χ = 1 then ((4 : ℕ).totient : ℂ) else 0) +
          ∑ j ∈ (Finset.Icc 1 2).filter Even,
            (cotangentPowerCoeff 2 j : ℂ) * (2 * 4 : ℂ) ^ j / (j * (χ.conductor : ℂ) ^ j) *
              (∏ p ∈ (4 : ℕ).primeFactors,
                (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) *
              ((χ.conductor : ℂ) ^ (j - 1) * ∑ k ∈ Finset.Icc 1 χ.conductor,
                (((Polynomial.bernoulli j).eval ((k : ℚ) / χ.conductor) : ℚ) : ℂ) *
                  χ.primitiveCharacter k)) ∧
    lhs = -2 ∧
    lhs ≠ 0 := by
  have hχ1 : (1 : DirichletCharacter ℂ 4) (-1) = 1 := MulChar.one_apply isUnit_one.neg
  have hlhs : ∑ k ∈ (Finset.Icc 1 4).filter (fun k => Nat.Coprime k 4),
      starRingEnd ℂ ((1 : DirichletCharacter ℂ 4) k) *
        (Complex.I * Real.cot (Real.pi * k / 4)) ^ 2 = -2 := by
    rw [filter_coprime_four]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), Nat.cast_one, mul_one,
      Nat.cast_ofNat, cot_pi_div_four, cot_three_pi_div_four]
    have h1 : (1 : DirichletCharacter ℂ 4) (1 : ZMod 4) = 1 := MulChar.one_apply isUnit_one
    have h3 : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide))
    rw [h1, h3]
    simp only [map_one, one_mul, Complex.ofReal_one, Complex.ofReal_neg, mul_neg, neg_sq]
    norm_num
  refine ⟨?_, hlhs, ?_⟩
  · exact sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_even
      (by norm_num) (by norm_num) (by decide) 1 hχ1
  · rw [hlhs]; norm_num

/-- Negative boundary test for `sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_odd`:
at `n = 4`, `r = 1`, `χ = 1`, all other hypotheses (`2 ≤ 4`, `Odd 1`) hold while `χ (-1) = 1 ≠ -1`,
and the odd-case formula genuinely fails (`LHS = 0 ≠ -2 = RHS`). -/
example :
    let χ : DirichletCharacter ℂ 4 := 1
    ∑ k ∈ (Finset.Icc 1 4).filter (fun k => Nat.Coprime k 4),
        starRingEnd ℂ (χ k) * (Complex.I * Real.cot (Real.pi * k / 4)) ^ 1 ≠
      (∑ k ∈ Finset.Icc 1 χ.conductor, starRingEnd ℂ (χ.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * k / χ.conductor)) *
        -∑ j ∈ (Finset.Icc 1 1).filter Odd,
          (cotangentPowerCoeff 1 j : ℂ) * (2 * 4 : ℂ) ^ j / (j * (χ.conductor : ℂ) ^ j) *
            (∏ p ∈ (4 : ℕ).primeFactors,
              (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) *
            ((χ.conductor : ℂ) ^ (j - 1) * ∑ k ∈ Finset.Icc 1 χ.conductor,
              (((Polynomial.bernoulli j).eval ((k : ℚ) / χ.conductor) : ℚ) : ℂ) *
                χ.primitiveCharacter k) := by
  dsimp only
  have hlhs : ∑ k ∈ (Finset.Icc 1 4).filter (fun k => Nat.Coprime k 4),
      starRingEnd ℂ ((1 : DirichletCharacter ℂ 4) k) *
        (Complex.I * Real.cot (Real.pi * k / 4)) ^ 1 = 0 := by
    rw [filter_coprime_four]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), pow_one, Nat.cast_one, mul_one,
      Nat.cast_ofNat, cot_pi_div_four, cot_three_pi_div_four]
    have h1 : (1 : DirichletCharacter ℂ 4) (1 : ZMod 4) = 1 := MulChar.one_apply isUnit_one
    have h3 : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide))
    rw [h1, h3]
    simp only [map_one, one_mul, Complex.ofReal_one, Complex.ofReal_neg]
    ring
  have hcond : (1 : DirichletCharacter ℂ 4).conductor = 1 := DirichletCharacter.conductor_one
  have hIcc : Finset.Icc 1 (1 : DirichletCharacter ℂ 4).conductor = {1} := by rw [hcond]; rfl
  have htau : ∑ k ∈ Finset.Icc 1 (1 : DirichletCharacter ℂ 4).conductor,
      starRingEnd ℂ ((1 : DirichletCharacter ℂ 4).primitiveCharacter k) *
        Complex.exp (2 * Real.pi * Complex.I * k / (1 : DirichletCharacter ℂ 4).conductor) = 1 := by
    rw [hIcc, Finset.sum_singleton, Nat.cast_one, map_one, map_one, one_mul, hcond,
      Nat.cast_one, mul_one, div_one, Complex.exp_two_pi_mul_I]
  have hpf4 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow 2 (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two]
  have hodd1 : (Finset.Icc 1 1).filter Odd = {1} := by decide
  have hc11 : cotangentPowerCoeff 1 1 = 1 := by
    simp [cotangentPowerCoeff, Nat.stirlingFirst]
  have hprim2 : (1 : DirichletCharacter ℂ 4).primitiveCharacter (2 : ℕ) = 1 := by
    have hsub : Subsingleton (ZMod (1 : DirichletCharacter ℂ 4).conductor) := by
      rw [hcond]; infer_instance
    rw [Subsingleton.elim ((2 : ℕ) : ZMod (1 : DirichletCharacter ℂ 4).conductor) 1, map_one]
  have hprim1 : (1 : DirichletCharacter ℂ 4).primitiveCharacter (1 : ℕ) = 1 := by
    rw [Nat.cast_one, map_one]
  have hB1 : ((Polynomial.bernoulli 1).eval ((1 : ℚ) / 1) : ℚ) = 1 / 2 := by
    rw [div_one, Polynomial.bernoulli_eval_one, bernoulli'_one]
  rw [hlhs, htau, one_mul, hodd1, Finset.sum_singleton, hc11, hpf4, Finset.prod_singleton,
    hprim2, hIcc, Finset.sum_singleton, hprim1, hcond]
  simp only [Nat.cast_one, pow_one, mul_one, one_mul, Nat.sub_self, pow_zero, map_one,
    Nat.cast_ofNat, hB1]
  norm_num

end MetaMathlibExt.Test
