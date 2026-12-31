/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.LinearCombination

/-!
# $C_n(q)/q^n$ as a sum over the solutions of $h(h + 1 + 2a) = 2n$

For every `n`, the Laurent polynomial `C_n(q)/q^n = (q - 2 + q⁻¹) P̄_n(q + q⁻¹)` equals the sum
of `(-1)^h (q^a + q^{-a})` over the pairs `(h, a)` with `1 ≤ h ≤ 2n`, `-n ≤ a ≤ n` and
`h (h + 1 + 2a) = 2n`, and two solutions with `h ≥ 1` and the same `|a|` coincide. For `n ≥ 1`
both claims restate part (i) of `kasselReutenauer_C_div_pow_increasingSequences`, since the `h`
consecutive integers `a + 1, …, a + h` sum to `n` exactly when `h (h + 1 + 2a) = 2n`. The source
states both claims for `n ≥ 1`; at `n = 0` they still hold (the sum side trivially, since
`P̄₀ = 0` and the range of `h` is empty).

Statements from C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer
Sequences*, Journal of Integer Sequences 29 (2026), Article 26.4.4
(arXiv:2507.15780).
-/

open Polynomial

namespace MetaMathlibExt

/-- For every natural number `h` and every integer `a`, twice the sum of the `h` consecutive
integers `a + 1, …, a + h` is `h (h + 1 + 2a)`. Same statement and induction as the private lemma
`twice_progression_sum` of `MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients`. -/
private theorem two_mul_sum_consecutive (h : ℕ) (a : ℤ) :
    2 * ∑ j ∈ Finset.Icc (a + 1) (a + h), j = (h : ℤ) * (h + 1 + 2 * a) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp)]
    linear_combination ih

/-- **$C_n(q)/q^n$ as a sum over the solutions of $h(h + 1 + 2a) = 2n$.** Let $n \ge 0$, let
$\bar P_n$ be the Kassel–Reutenauer polynomial, and write $C_n(q)/q^n$ for the Laurent polynomial
$(q - 2 + q^{-1})\,\bar P_n(q + q^{-1})$ in $\mathbb{Z}[q, q^{-1}]$. Then
$$\frac{C_n(q)}{q^n} = \sum_{(h, a)} (-1)^h \left(q^a + q^{-a}\right),$$
where the sum runs over the pairs of integers $(h, a)$ with $1 \le h \le 2n$, $-n \le a \le n$
and $h(h + 1 + 2a) = 2n$. Moreover, if $h, h'$ are positive integers and $a, a'$ are
integers with $h(h + 1 + 2a) = 2n$, $h'(h' + 1 + 2a') = 2n$ and $|a| = |a'|$, then $h = h'$
and $a = a'$.

For $n \ge 1$, every pair of integers $(h, a)$ with $h \ge 1$ and $h(h + 1 + 2a) = 2n$ satisfies
$h \le 2n$ and $|a| \le n$, so the sum runs over all such pairs.

The source's Lemma 5.2 is the special case $n \ge 1$. At $n = 0$ both sides of the identity are
$0$, since $\bar P_0 = 0$ by the library's convention and no $h$ satisfies $1 \le h \le 0$; and
the uniqueness claim holds because $h \ge 1$ and $h(h + 1 + 2a) = 0$ force $a < 0$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Lemma 5.2
(`jis-2026-26.4.4-lem-22`). -/
public theorem kasselReutenauer_C_div_pow_eq_sum (n : ℕ) :
    (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) *
        aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
          (kasselReutenauerPoly n) =
      ∑ p ∈ (Finset.Icc 1 (2 * n) ×ˢ Finset.Icc (-(n : ℤ)) n).filter
          (fun p : ℕ × ℤ => (p.1 : ℤ) * (p.1 + 1 + 2 * p.2) = 2 * n),
        (-1) ^ p.1 * (LaurentPolynomial.T p.2 + LaurentPolynomial.T (-p.2)) ∧
    ∀ h h' : ℕ, ∀ a a' : ℤ, 1 ≤ h → 1 ≤ h' → (h : ℤ) * (h + 1 + 2 * a) = 2 * n →
      (h' : ℤ) * (h' + 1 + 2 * a') = 2 * n → |a| = |a'| → h = h' ∧ a = a' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨by simp [kasselReutenauerPoly, kasselReutenauerCoeff], ?_⟩
    intro h h' a a' hh hh' e e' hab
    -- At `n = 0` the second factors vanish, so both offsets are negative.
    have f := (mul_eq_zero.mp (e.trans (by simp))).resolve_left (by omega)
    have f' := (mul_eq_zero.mp (e'.trans (by simp))).resolve_left (by omega)
    rw [abs_of_neg (by omega), abs_of_neg (by omega)] at hab
    omega
  · have hsum (h : ℕ) (a : ℤ) : (h : ℤ) * (h + 1 + 2 * a) = 2 * n ↔
        ∑ j ∈ Finset.Icc (a + 1) (a + h), j = n := by
      rw [← two_mul_sum_consecutive]
      omega
    simp only [hsum]
    have main := kasselReutenauer_C_div_pow_increasingSequences n hn
    exact ⟨main.1, main.2.1⟩

end MetaMathlibExt
