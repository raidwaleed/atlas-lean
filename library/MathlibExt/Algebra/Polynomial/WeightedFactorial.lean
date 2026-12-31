/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Ring

/-! # Integral coefficients of weighted binomial polynomials -/

open Polynomial

namespace MathlibExt

/-- **Integer form of a weighted binomial polynomial.** For a positive integer $m$ and arbitrary
integer weights $a_0,\ldots,a_m$, set $f(X)=\sum_{j=0}^m a_j\binom{2m}{m-j}X^j/j!$ over $\mathbb Q$.
The polynomial $G=m!f$ has integer coefficients. For $0\le j\le m$ its coefficient at $X^j$ is
$a_j\binom mj\prod_{k=m+j+1}^{2m} k$, giving $a_m$ at the top index by the empty product and
$a_0\prod_{k=m+1}^{2m} k$ at zero. For each natural number $d$, $G$ has a rational polynomial
divisor of degree $d$ exactly when $f$ does.

The formula is derived here. The hypothesis $1\le m$ specifies the positive indices of the
family; the same identities also hold at $m=0$ since $0! = 1$. -/
public theorem weighted_binomial_integral_polynomial :
  (∀ (m : ℕ) (a : ℕ → ℤ), 1 ≤ m →
    let f := ∑ j ∈ Finset.range (m+1), C ((a j:ℚ) * (2*m).choose (m-j) / j.factorial) * X^j
    let b := fun j : ℕ => a j * (m.choose j:ℤ) * ∏ k ∈ Finset.Icc (m+j+1) (2*m), (k:ℤ)
    let G := C (m.factorial:ℚ) * f
    G = (∑ j ∈ Finset.range (m+1), C (b j:ℚ) * X^j) ∧
     (∀ j : ℕ, ∃ z : ℤ, G.coeff j = z) ∧ G.coeff m = a m ∧
     G.coeff 0 = ((a 0 * ∏ k ∈ Finset.Icc (m+1) (2*m), (k:ℤ) : ℤ):ℚ) ∧
     ∀ d : ℕ, ((∃ p : ℚ[X], p.degree = d ∧ p ∣ G) ↔ ∃ p : ℚ[X], p.degree = d ∧ p ∣ f)) := by
  intro m a _hm f b G
  have hG : G = ∑ j ∈ Finset.range (m + 1), C (b j : ℚ) * X ^ j := by
    unfold G f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have tail : (∏ k ∈ Finset.Icc (m + j + 1) (2 * m), k) =
        (m - j).factorial * (2 * m).choose (m - j) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
        show Order.succ (2 * m) - (m + j + 1) = m - j by rw [Order.succ_eq_add_one]; omega,
        ← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose,
        show m + j + (m - j) = 2 * m by omega]
    rw [← mul_assoc, ← C_mul]
    apply congrArg (fun q : ℚ ↦ C q * X ^ j)
    unfold b
    rw [← mul_div_assoc, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
      ← Nat.cast_prod, tail, ← Nat.choose_mul_factorial_mul_factorial h]
    push_cast
    ring
  have coeff (j : ℕ) : G.coeff j = if j ≤ m then (b j : ℚ) else 0 := by
    rw [hG, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨hG, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [coeff]
    split
    · exact ⟨b j, rfl⟩
    · exact ⟨0, Int.cast_zero.symm⟩
  · rw [coeff]
    simp [b, Finset.Icc_eq_empty_of_lt (show 2 * m < m + m + 1 by omega)]
  · rw [coeff]
    simp [b]
  · intro d
    exact exists_congr fun p ↦ and_congr_right' (dvd_C_mul
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))

end MathlibExt
