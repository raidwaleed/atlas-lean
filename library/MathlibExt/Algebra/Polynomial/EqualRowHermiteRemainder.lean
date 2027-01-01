/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Defs
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian
public import MathlibExt.Algebra.Polynomial.Wronskian

/-!
# Normalized Hermite remainder for two equal rows
-/

open Polynomial

namespace MetaMathlibExt

/-- **Normalized equal-row Hermite remainder.** For a positive integer $n$, the remainder
$R_{(n,n)}$ for the partition $(n,n)$ of $2n$ is a polynomial in $\mathbb Z[x]$ with
$R_{(n,n)}(0) \ne 0$. In the original variable $x$, with Vandermonde factor $1$ and no power
of $x$ removed, it is the Wronskian determinant of the probabilists' Hermite polynomials
$\mathrm{He}_n,\mathrm{He}_{n+1}$, namely
$\mathrm{He}_n\mathrm{He}'_{n+1}-\mathrm{He}'_n\mathrm{He}_{n+1}$ with formal derivatives.

Source: [Codruţ Grosu and Corina Grosu, *The irreducibility of some Wronskian Hermite polynomials*,
Indagationes Mathematicae (N.S.) 32 (2021), 456–497 (arXiv:2007.00065v1, Definition 1 and
remainder convention, p. 2; §6, proofs of Lemmas 34 and 37, pp. 19 and 21)][grosu2021wronskian]
(not read; unverified). -/
@[expose] public noncomputable def equalRowHermiteRemainder (n : ℕ+) :
    {R : ℤ[X] // R = polynomialWronskian ![hermite n, hermite ((n : ℕ) + 1)] ∧
      R = wronskian (hermite n) (hermite ((n : ℕ) + 1)) ∧ R.eval 0 ≠ 0} := by
  refine ⟨wronskian (hermite n) (hermite ((n : ℕ) + 1)), ?_, rfl, ?_⟩
  · let P : Fin 2 → ℤ[X] := ![hermite n, hermite ((n : ℕ) + 1)]
    exact (Matrix.det_fin_two (Matrix.of fun i j : Fin 2 ↦ derivativeFinsupp (P i) j.val)).symm
  · have nz (m k : ℕ) (hle : k ≤ m) (he : Even (m + k)) : (hermite m).coeff k ≠ 0 := by
      rw [coeff_hermite_of_even_add he]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide))
        (Int.ofNat_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'))
        (Int.ofNat_ne_zero.mpr (Nat.choose_pos hle).ne')
    have deriv (p : ℤ[X]) : (derivative p).eval 0 = p.coeff 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp
    rw [wronskian, eval_sub, eval_mul, eval_mul, deriv, deriv,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
    rcases Nat.even_or_odd (n : ℕ) with he | ho
    · have hodd : Odd ((n : ℕ) + 1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr he)
      rw [coeff_hermite_of_odd_add (n := (n : ℕ)) (k := 1) hodd, zero_mul, sub_zero]
      exact mul_ne_zero (nz _ _ (Nat.zero_le _) he)
        (nz _ _ (Nat.succ_pos _) (he.add even_two))
    · rw [coeff_hermite_of_odd_add (n := (n : ℕ)) (k := 0) ho, zero_mul, zero_sub]
      have he : Even ((n : ℕ) + 1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ho)
      exact neg_ne_zero.mpr (mul_ne_zero (nz _ _ n.pos he) (nz _ _ (Nat.zero_le _) he))

end MetaMathlibExt
