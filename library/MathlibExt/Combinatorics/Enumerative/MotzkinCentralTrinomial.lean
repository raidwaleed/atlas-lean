/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Polynomial.Coeff

namespace MetaMathlibExt

@[expose] public section

open scoped BigOperators

/-! # Recurrence linking Motzkin numbers and central trinomial coefficients

This file gives a binomial-sum formula for central trinomial coefficients and uses it to prove
their recurrence with the Catalan-weighted sums defining the Motzkin numbers.
-/

private theorem motzkinTri_trinomialCoefficient_self_eq_sum_range (n : ℕ) :
    trinomialCoefficient n n =
      ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).choose k := by
  rw [trinomialCoefficient, show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) =
    1 + Polynomial.X * (1 + Polynomial.X) by ring, add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [one_pow, one_mul, mul_pow, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow_mul',
    ite_eq_left (Nat.sub_le n k), Polynomial.coeff_one_add_X_pow,
    Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hk), Nat.mul_comm, Nat.cast_id, Nat.cast_id]

/-- **Central trinomial coefficients as a binomial sum.** For every natural number $n$, the
coefficient of $X^n$ in $(1 + X + X^2)^n$ equals
$\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \binom{2k}{k}$. -/
public theorem trinomialCoefficient_self_eq_sum (n : ℕ) :
    trinomialCoefficient n n =
      ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k := by
  rw [motzkinTri_trinomialCoefficient_self_eq_sum_range,
    ← Finset.sum_subset (Finset.range_mono (by omega : n / 2 + 1 ≤ n + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_mul (by omega), show 2 * k - k = k by omega]
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : n - k < k), Nat.mul_zero]

/-- For any `f : ℕ → ℕ` and `n / 2 + 1 ≤ r`, $\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} f(k)$
equals the same sum over `0 ≤ k < r`, since $\binom{n}{2k} = 0$ when $n < 2k$. -/
private theorem motzkinTri_sum_range_choose_even_of_le (f : ℕ → ℕ) (n r : ℕ) (h : n / 2 + 1 ≤ r) :
    ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * f k =
      ∑ k ∈ Finset.range r, n.choose (2 * k) * f k := by
  apply Finset.sum_subset (Finset.range_subset_range.2 h)
  intro k _ hk
  rw [Finset.mem_range] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega : n < 2 * k), Nat.zero_mul]

private theorem motzkinTri_pascal (n : ℕ) :
    trinomialCoefficient (n + 1) (n + 1) =
      trinomialCoefficient n n +
        ∑ i ∈ Finset.range (n + 1),
          n.choose (2 * i + 1) * (2 * i + 2).choose (i + 1) := by
  rw [trinomialCoefficient_self_eq_sum, trinomialCoefficient_self_eq_sum,
    motzkinTri_sum_range_choose_even_of_le _ (n + 1) (n + 2) (by omega),
    motzkinTri_sum_range_choose_even_of_le _ n (n + 2) (by omega),
    Finset.sum_range_succ', Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.mul_add_one, Nat.choose_succ_succ' n, Nat.add_mul, Finset.sum_add_distrib,
    Nat.mul_zero, Nat.choose_zero_right]
  exact (Nat.add_assoc ..).trans (Nat.add_comm ..)

private theorem motzkinTri_central_choose_eq_catalan (i : ℕ) :
    (2 * i + 2).choose (i + 1) = 2 * (2 * i + 1) * catalan i := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < i + 1)
  change (i + 1) * Nat.centralBinom (i + 1) = _
  rw [Nat.succ_mul_centralBinom_succ, ← succ_mul_catalan_eq_centralBinom]
  ring

private theorem motzkinTri_term (n i : ℕ) :
    (n + 1).choose (2 * i + 1) * (2 * i + 2).choose (i + 1) =
      2 * (n + 1) * (n.choose (2 * i) * catalan i) := by
  calc
    _ = 2 * ((n + 1).choose (2 * i + 1) * (2 * i + 1)) * catalan i := by
      rw [motzkinTri_central_choose_eq_catalan]
      ring
    _ = _ := by
      rw [← Nat.add_one_mul_choose_eq]
      ring

/--
**Recurrence linking central trinomial coefficients and Motzkin numbers.** For $n \in \mathbb{N}$
let $T_n$ be the central trinomial coefficient, the coefficient of $X^n$ in $(1 + X + X^2)^n$.
Let $M : \mathbb{N} \to \mathbb{N}$ be any function with
$M_n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} C_k$ for every $n$, where $C_k$ is the
$k$-th Catalan number (these sums are the Motzkin numbers). Then for every $n \ge 1$,
$T_{n+1} = T_n + 2n \, M_{n-1}$.

The source attributes the recurrence to Barcucci, Pinzani, and Sprugnoli, "The Motzkin family",
and proves it with hybrid-polynomial operator calculus; the proof here instead uses the binomial
sum for $T_n$ and an elementary termwise binomial identity.

Proves `Wanted` entry `motzkin_central_trinomial_recurrence`.

Source: P. Blasiak, G. Dattoli, A. Horzela, K. A. Penson, and K. Zhukovsky,
"Motzkin Numbers, Central Trinomial Coefficients and Hybrid Polynomials,"
Journal of Integer Sequences 11 (2008), Article 08.1.1, Theorem (equation
eq34), lines 459–464,
https://cs.uwaterloo.ca/journals/JIS/VOL11/Penson/penson131.tex
-/
public theorem motzkin_central_trinomial_recurrence
    (M : ℕ → ℕ)
    (hM : ∀ n, M n =
      ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * catalan k) :
    ∀ n, 1 ≤ n →
      trinomialCoefficient (n + 1) (n + 1) =
        trinomialCoefficient n n + 2 * n * M (n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [motzkinTri_pascal, Nat.add_sub_cancel, hM,
    motzkinTri_sum_range_choose_even_of_le catalan m (m + 1 + 1) (by omega), Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => motzkinTri_term m i)

end

end MetaMathlibExt
