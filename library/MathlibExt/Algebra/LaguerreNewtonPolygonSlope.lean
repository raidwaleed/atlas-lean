/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The Newton polygon of a Laguerre-type polynomial at a prime

Let `n` and `r` be natural numbers and let `p` be a prime with `n < 2 * p`, `p + 2 < n` and `r < p`,
and let `b_j = n.choose j * ((r + 1) * ⋯ * (r + j))` be the coefficient of `x ^ (n - j)` in the
polynomial, for `j ≤ n`. Legendre's formula for factorials of numbers below `p ^ 2` gives the
`p`-adic valuations of the `b_j`. The minimum of `p * v_p(b_j) - j` is attained at
`J = min (n - p) (p - 1 - r)` and at `p + J`.

## References

* A. Jindal, S. Laishram and R. Sarma, *Irreducibility and Galois groups of generalized Laguerre
  polynomials*, Journal of Number Theory 183 (2018), 388–406 (not read; unverified).
-/

public section

namespace WantedExt.Algebra.LaguerreNewtonPolygonSlopeWanted

open scoped BigOperators

-- Legendre's formula for `k < p ^ 2`: only the multiples of `p` count.
private theorem padicValNat_factorial_of_lt_sq {p k : ℕ} [hp : Fact p.Prime] (hk : k < p ^ 2) :
    padicValNat p k.factorial = k / p := by
  rw [Nat.padicValNat_def, multiplicity_factorial (b := 2) (Nat.log_lt_of_lt_pow' two_ne_zero hk)]
  simp

-- The valuation of the `j`-th coefficient, from Legendre's formula.
private theorem padicValNat_coeff {n r p j : ℕ} [hp : Fact p.Prime] (hlo : n < 2 * p)
    (hhi : p + 2 < n) (hr : r < p) (hj : j ≤ n) :
    padicValNat p (n.choose j * ∏ i ∈ Finset.range j, (r + (i + 1))) + j / p + (n - j) / p =
      1 + (r + j) / p := by
  have hp3 : 3 ≤ p := by omega
  have hsq : 3 * p ≤ p ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right p hp3
  have hprod : r.factorial * ∏ i ∈ Finset.range j, (r + (i + 1)) = (r + j).factorial := by
    rw [← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => by ring)
  have hmul : n.choose j * (∏ i ∈ Finset.range j, (r + (i + 1))) * j.factorial *
      (n - j).factorial * r.factorial = n.factorial * (r + j).factorial := by
    rw [← hprod, ← Nat.choose_mul_factorial_mul_factorial hj]
    ring
  have hb : n.choose j * ∏ i ∈ Finset.range j, (r + (i + 1)) ≠ 0 :=
    mul_ne_zero (Nat.choose_pos hj).ne' (Finset.prod_ne_zero_iff.2 fun i _ => by omega)
  have h := congrArg (padicValNat p) hmul
  have mul' {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
      padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
    simp only [Nat.padicValNat_def]
    exact Nat.multiplicity_mul ha hb
  have hj' := j.factorial_ne_zero
  have hnj := (n - j).factorial_ne_zero
  rw [mul' (mul_ne_zero (mul_ne_zero hb hj') hnj) r.factorial_ne_zero,
    mul' (mul_ne_zero hb hj') hnj, mul' hb hj',
    mul' n.factorial_ne_zero (r + j).factorial_ne_zero,
    padicValNat_factorial_of_lt_sq (by omega), padicValNat_factorial_of_lt_sq (by omega),
    padicValNat_factorial_of_lt_sq (by omega), padicValNat_factorial_of_lt_sq (by omega),
    padicValNat_factorial_of_lt_sq (by omega), Nat.div_eq_of_lt hr,
    show n / p = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)] at h
  omega

/-- **A Laguerre Newton polygon edge of slope $1/p$.** Let $n\ge 1$ and $r\ge 0$
be integers, and let $p$ be a prime satisfying $n/2<p<n-2$ and $r<p$.
Write $P_{n,r}(x)=\sum_{j=0}^{n} b_j x^{n-j}$, where
$b_j=\binom{n}{j}\prod_{i=1}^{j}(r+i)$ and the empty product is $1$.
For $b>0$, let $v_p(b)$ be the largest nonnegative integer $e$ such that $p^e$ divides $b$.
The lower convex hull of the points $(j,v_p(b_j))$, indexed from left to right by
$0\le j\le n$, has an edge of slope $1/p$. Equivalently, the minimum of
$p\,v_p(b_j)-j$ on these indices is attained at two distinct indices.

Source: Ankita Jindal, Shanta Laishram and Ritumoni Sarma, “Irreducibility and Galois
groups of generalized Laguerre polynomials $L_n^{(-1-n-r)}(x)$”, Journal of Number
Theory 183 (2018), 388–406, doi:10.1016/j.jnt.2017.08.003; locations in
arXiv:1901.01071v1, Definition 3 and the proof of Lemma 3.7. -/
theorem exists_edge_slope_one_div_prime (n r p : ℕ)
    (_hn : 1 ≤ n) (_hp : p.Prime) (_hlo : n < 2 * p)
    (_hhi : p + 2 < n) (_hr : r < p) :
    let b : ℕ → ℕ := fun j =>
      n.choose j * (∏ i ∈ Finset.range j, (r + (i + 1)))
    let P : Polynomial ℕ :=
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (b j) * Polynomial.X ^ (n - j)
    let offset : ℕ → ℤ := fun j =>
      (p : ℤ) * (padicValNat p (P.coeff (n - j)) : ℤ) - (j : ℤ)
    ∃ a c : ℕ, a < c ∧ c ≤ n ∧ offset a = offset c ∧
      ∀ j : ℕ, j ≤ n → offset a ≤ offset j := by
  intro b P offset
  have : Fact p.Prime := ⟨_hp⟩
  have hP (j : ℕ) (hj : j ≤ n) : P.coeff (n - j) = b j := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega))
      fun i hi hij => ite_eq_right (by have := Finset.mem_range.1 hi; omega)]
    simp
  have key (j : ℕ) (hj : j ≤ n) : padicValNat p (P.coeff (n - j)) + j / p + (n - j) / p =
      1 + (r + j) / p := by
    rw [hP j hj]
    exact padicValNat_coeff _hlo _hhi _hr hj
  -- The quotients by `p` take the values `0`, `1` and `2`.
  have hdiv (k : ℕ) (hk : k < 3 * p) :
      k / p = 0 ∧ k < p ∨ k / p = 1 ∧ p ≤ k ∧ k < 2 * p ∨ k / p = 2 ∧ 2 * p ≤ k := by
    have hp := _hp.pos
    have h₁ := Nat.div_mul_le_self k p
    have h₂ := Nat.lt_div_mul_add hp (a := k)
    have h₃ : k / p < 3 := (Nat.div_lt_iff_lt_mul hp).2 hk
    interval_cases k / p <;> omega
  have hval (j : ℕ) (hj : j ≤ n) :
      j < p ∧ r + j < p ∧ j + p ≤ n ∧ offset j = -(j : ℤ) ∨
      p ≤ j ∧ r + j < 2 * p ∧ offset j = (p : ℤ) - j ∨
      (p ≤ r + j ∨ n < j + p) ∧ j < p ∧ (p : ℤ) - j ≤ offset j ∨
      2 * p ≤ r + j ∧ (p : ℤ) - j + p ≤ offset j := by
    have hk := key j hj
    have hoff : offset j = (p : ℤ) * (padicValNat p (P.coeff (n - j)) : ℤ) - (j : ℤ) := rfl
    rw [hoff]
    generalize padicValNat p (P.coeff (n - j)) = e at hk
    have h₁ := hdiv j (by omega)
    have h₂ := hdiv (n - j) (by omega)
    have h₃ := hdiv (r + j) (by omega)
    have he : e ≤ 3 := by omega
    interval_cases e <;> push_cast <;> omega
  have hJ : min (n - p) (p - 1 - r) ≤ n := by omega
  have hJ' : p + min (n - p) (p - 1 - r) ≤ n := by omega
  refine ⟨min (n - p) (p - 1 - r), p + min (n - p) (p - 1 - r), by omega, hJ', ?_, fun j hj => ?_⟩
  · have h₁ := hval _ hJ
    have h₂ := hval _ hJ'
    push_cast at h₁ h₂
    omega
  · have h₁ := hval _ hJ
    have h₂ := hval j hj
    push_cast at h₁
    omega

end WantedExt.Algebra.LaguerreNewtonPolygonSlopeWanted
