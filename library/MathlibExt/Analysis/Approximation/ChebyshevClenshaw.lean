/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Clenshaw's recurrence for Chebyshev series

Clenshaw's algorithm evaluates a finite Chebyshev series `∑_{k=0}^{n} a_k T_k(x)` without
computing the Chebyshev polynomials `T_k` themselves. One runs the backward recurrence
`b_k = a_k + 2 x b_{k+1} - b_{k+2}` for `k = n, n - 1, …, 0`, starting from
`b_{n+1} = b_{n+2} = 0`, and returns `b_0 - x b_1` (C. W. Clenshaw, *A note on the summation of
Chebyshev series*, Mathematical Tables and Other Aids to Computation 9 (1955), 118–120 (not read;
unverified)).

`clenshawB` is the backward recurrence, over any commutative ring. `sum_mul_eval_T_eq_clenshaw`
is the identity `∑_{k=0}^{n} a_k T_k(x) = b_0 - x b_1` for every element `x` of the ring, and
`sum_smul_T_eq_clenshaw` is the same identity between polynomials, obtained by taking the ring
of polynomials and `x = X`.

The proof is a downward induction on `j`: the tail `∑_{k=j}^{n} a_k T_k(x)` equals
`b_j T_j(x) - b_{j+1} T_{j-1}(x)`, using the three-term recurrence
`T_{j+1} = 2 X T_j - T_{j-1}`, which holds for every integer index `j` (Mathlib indexes `T` by
`ℤ`, with `T_{-1} = T_1 = X`). At `j = 0` the right side is `b_0 - x b_1`.
-/

@[expose] public section

open Finset Polynomial

namespace Polynomial.Chebyshev

variable {R : Type*} [CommRing R]

/-- **Clenshaw's backward recurrence.** For coefficients `a_0, a_1, …` in a commutative ring
`R`, a degree bound `n` and a point `x ∈ R`, `clenshawB a n x k` is the element `b_k` of `R`
defined by `b_k = 0` for every `k > n` (in particular `b_{n+1} = b_{n+2} = 0`) and
`b_k = a_k + 2 x b_{k+1} - b_{k+2}` for `k = n, n - 1, …, 0`. Only `a_0, …, a_n` enter. -/
def clenshawB (a : ℕ → R) (n : ℕ) (x : R) (k : ℕ) : R :=
  if h : n < k then 0
  else a k + 2 * x * clenshawB a n x (k + 1) - clenshawB a n x (k + 2)
termination_by n + 1 - k
decreasing_by all_goals omega

private theorem clenshawB_of_lt {a : ℕ → R} {n : ℕ} {x : R} {k : ℕ} (h : n < k) :
    clenshawB a n x k = 0 := by
  rw [clenshawB]
  simp only [h, ↓reduceDIte]

private theorem clenshawB_of_le {a : ℕ → R} {n : ℕ} {x : R} {k : ℕ} (h : k ≤ n) :
    clenshawB a n x k =
      a k + 2 * x * clenshawB a n x (k + 1) - clenshawB a n x (k + 2) := by
  rw [clenshawB]
  simp only [show ¬n < k from not_lt.mpr h, ↓reduceDIte]

/-- The tail `∑_{k=j}^{n} a_k T_k(x)` equals `b_j T_j(x) - b_{j+1} T_{j-1}(x)` for `j ≤ n + 1`. -/
private theorem sum_Ico_mul_eval_T_eq (a : ℕ → R) (n : ℕ) (x : R) :
    ∀ i j : ℕ, i + j = n + 1 →
      ∑ k ∈ Ico j (n + 1), a k * (T R k).eval x =
        clenshawB a n x j * (T R j).eval x -
          clenshawB a n x (j + 1) * (T R ((j : ℤ) - 1)).eval x := by
  intro i
  induction i with
  | zero =>
    intro j hj
    rw [zero_add] at hj
    subst hj
    rw [Ico_self, sum_empty, clenshawB_of_lt (Nat.lt_succ_self n),
      clenshawB_of_lt (by omega : n < n + 1 + 1)]
    ring
  | succ i ih =>
    intro j hj
    have hjn : j ≤ n := by omega
    rw [sum_eq_sum_Ico_succ_bot (by omega), ih (j + 1) (by omega),
      clenshawB_of_le hjn]
    have hT : (T R ((j + 1 : ℕ) : ℤ)).eval x =
        2 * x * (T R (j : ℤ)).eval x - (T R ((j : ℤ) - 1)).eval x := by
      rw [Nat.cast_succ, T_add_one]
      simp
    have hT' : T R (((j + 1 : ℕ) : ℤ) - 1) = T R (j : ℤ) := by
      congr 1
      push_cast
      ring
    rw [hT, hT']
    ring

/-- **Clenshaw's recurrence for Chebyshev series.** Let `R` be a commutative ring, let
`a_0, …, a_n ∈ R` and `x ∈ R`, and let `b_k = clenshawB a n x k` be given by `b_k = 0` for
`k > n` and `b_k = a_k + 2 x b_{k+1} - b_{k+2}` for `k = n, n - 1, …, 0`. Then
`∑_{k=0}^{n} a_k T_k(x) = b_0 - x b_1`, where `T_k` is the Chebyshev polynomial of the first
kind (`T_0 = 1`, `T_1 = X`, `T_{k+2} = 2 X T_{k+1} - T_k`). There is no hypothesis on `n`, on `x`
or on the coefficients, and the `a_k` with `k > n` play no role. For `n = 0` both sides are
`a_0`, since `b_0 = a_0` and `b_1 = 0`.
(C. W. Clenshaw, *A note on the summation of Chebyshev series*, Mathematical Tables and Other
Aids to Computation 9 (1955), 118–120 (not read; unverified).) -/
theorem sum_mul_eval_T_eq_clenshaw (a : ℕ → R) (n : ℕ) (x : R) :
    ∑ k ∈ range (n + 1), a k * (T R k).eval x =
      clenshawB a n x 0 - x * clenshawB a n x 1 := by
  rw [range_eq_Ico, sum_Ico_mul_eval_T_eq a n x (n + 1) 0 (by omega)]
  simp [mul_comm]

/-- **Clenshaw's recurrence as a polynomial identity.** Let `R` be a commutative ring and
`a_0, …, a_n ∈ R`. Run Clenshaw's backward recurrence in the polynomial ring `R[X]` with the
constant coefficients `a_k` and the point `X`: `B_k = 0` for `k > n` and
`B_k = a_k + 2 X B_{k+1} - B_{k+2}` for `k = n, n - 1, …, 0`. Then the Chebyshev series
`∑_{k=0}^{n} a_k T_k` equals the polynomial `B_0 - X B_1`, where `T_k` is the Chebyshev polynomial
of the first kind. There is no hypothesis on `n` or on the coefficients, and the `a_k` with
`k > n` play no role. For `n = 0` both sides are the constant `a_0`. The proof applies
`sum_mul_eval_T_eq_clenshaw` to the ring `R[X]` and the point `X`. -/
theorem sum_smul_T_eq_clenshaw (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ range (n + 1), a k • T R k =
      clenshawB (fun k => Polynomial.C (a k)) n X 0 -
        X * clenshawB (fun k => Polynomial.C (a k)) n X 1 := by
  rw [← sum_mul_eval_T_eq_clenshaw]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_eq_C_mul, ← map_T (Polynomial.C : R →+* R[X]), eval_map, eval₂_C_X]

end Polynomial.Chebyshev
