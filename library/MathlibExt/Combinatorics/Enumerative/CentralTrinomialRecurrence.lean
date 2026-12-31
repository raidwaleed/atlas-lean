/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-- **Pascal rule for trinomial coefficients.** For natural numbers $n$ and $k$, the trinomial
coefficients $T(n, k) = [x^k](1 + x + x^2)^n$, read in the rationals, satisfy
$T(n + 1, k + 2) = T(n, k + 2) + T(n, k + 1) + T(n, k)$. -/
private lemma pascal_row (n k : ℕ) :
    (trinomialCoefficient (n + 1) (k + 2) : ℚ) =
      trinomialCoefficient n (k + 2) + trinomialCoefficient n (k + 1) +
        trinomialCoefficient n k := by
  simp only [trinomialCoefficient, pow_succ _ n, mul_add, mul_one, Polynomial.coeff_add,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_pow, Nat.cast_add]

/-- For natural numbers $m$ and $k$, the trinomial coefficients $T(m, k) = [x^k](1 + x + x^2)^m$,
read in the rationals, satisfy
$(k + 2)\,T(m + 1, k + 2) = (m + 1)\,(T(m, k + 1) + 2\,T(m, k))$.
This is the absorption identity `trinomialCoefficient_absorption` in row $m + 1$ and
column $k + 2$, with the denominator $m + 1$ cleared. -/
private lemma deriv_coeff (m k : ℕ) :
    (k + 2 : ℚ) * trinomialCoefficient (m + 1) (k + 2) =
      (m + 1) * (trinomialCoefficient m (k + 1) + 2 * trinomialCoefficient m k) := by
  have h := trinomialCoefficient_absorption (m + 1) (k + 2) m.succ_pos
  simp only [Nat.add_sub_cancel, show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega,
    show k + 2 - 1 = k + 1 by omega, ↓reduceIte] at h
  rw [div_mul_eq_mul_div₀, div_eq_iff (by positivity)] at h
  push_cast at h
  linear_combination h

private lemma tri_two_two : trinomialCoefficient 2 2 = 3 := by
  unfold trinomialCoefficient
  have h : ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ 2)
      = 1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by ring
  rw [h]
  simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/--
**Three-term recurrence for central trinomial coefficients.** For a natural number $m$, let
$T_m$ be the central trinomial coefficient, the coefficient of $x^m$ in $(1 + x + x^2)^m$.
For every natural number $n$ the following holds, where for $n = 0$ the index $n - 1$ is read
as $0$ (the last term then vanishes, since $3n = 0$):
$$(n + 1)\,T_{n+1} = (2n + 1)\,T_n + 3n\,T_{n-1}.$$

Proves `Wanted` entry `centralTrinomialCoeff_three_term_recurrence`.

Source: P. Blasiak, G. Dattoli, A. Horzela, K. A. Penson, and K. Zhukovsky,
"Motzkin Numbers, Central Trinomial Coefficients and Hybrid Polynomials,"
Journal of Integer Sequences 11 (2008), Article 08.1.1,
Corollary containing Equation (24), lines 364–369,
<https://cs.uwaterloo.ca/journals/JIS/VOL11/Penson/penson131.tex>.
-/
theorem centralTrinomialCoeff_three_term_recurrence (n : ℕ) :
    (n + 1) * trinomialCoefficient (n + 1) (n + 1) =
      (2 * n + 1) * trinomialCoefficient n n +
        3 * n * trinomialCoefficient (n - 1) (n - 1) := by
  obtain _ | _ | t := n
  · simp [trinomialCoefficient_zero_zero, trinomialCoefficient_one_one]
  · simp [trinomialCoefficient_one_one, tri_two_two, trinomialCoefficient_zero_zero]
  · -- Eliminate the four off-diagonal coefficients of rows `t + 1` and `t + 2` over `ℚ`.
    rw [← Nat.cast_inj (R := ℚ), Nat.add_sub_cancel]
    have h₁ := deriv_coeff (t + 2) (t + 1)
    have h₂ := pascal_row (t + 2) (t + 1)
    have h₃ := deriv_coeff (t + 1) (t + 1)
    have h₄ := deriv_coeff (t + 1) t
    have h₅ := pascal_row (t + 1) t
    push_cast at h₁ h₃ h₄ ⊢
    linear_combination -h₁ + 2 * (t + 3) * h₂ + 2 * h₃ + h₄ - 2 * (t + 2) * h₅

end MetaMathlibExt
