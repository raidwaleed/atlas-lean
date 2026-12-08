/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Resultant identity for pairwise products

Proves Theorem 14 (`jis-2024-24.1.3-thm-14`) of Ira M. Gessel and Ishan Kar,
*Binomial Convolutions for Rational Power Series*, Journal of Integer Sequences 27 (2024),
Article 24.1.3 (arXiv `2304.10426`).

The resultant is taken in the outer variable of a polynomial over `K[X]`.
-/

namespace MetaMathlibExt

open Polynomial

/-- **Resultant identity for pairwise products.** Let $K$ be a field of characteristic $0$, let
$m, n \ge 0$ be integers, and let $\alpha_1, \dots, \alpha_m$ and $\beta_1, \dots, \beta_n$ be
elements of $K$. Regard $f(y) = \prod_{i=1}^{m} (1 - \alpha_i y)$ and
$g(y) = \prod_{j=1}^{n} (y - \beta_j x)$ as polynomials in $y$ with coefficients in $K[x]$,
and let $\operatorname{Res}_{m,n}(f, g)$ be the determinant of their Sylvester matrix formed with
the formal degrees $m$ and $n$. Then in $K[x]$

$$
\prod_{i=1}^{m} \prod_{j=1}^{n} (1 - \alpha_i \beta_j x) = (-1)^{mn} \operatorname{Res}_{m,n}(f, g).
$$

With $U(x) = \prod_{i=1}^{m} (1 - \alpha_i x)$ and $V(x) = \prod_{j=1}^{n} (1 - \beta_j x)$, these
are $f(y) = U(y)$ and $g(y) = y^n V(x / y)$, the form used in the source.

Source: Ira M. Gessel and Ishan Kar, *Binomial Convolutions for Rational Power Series*,
Journal of Integer Sequences 27 (2024), Article 24.1.3, Theorem 14 (`jis-2024-24.1.3-thm-14`). -/
public theorem prod_one_sub_mul_eq_resultant {K : Type*} [Field K] [CharZero K] (m n : ℕ)
    (α : Fin m → K) (β : Fin n → K) :
    ∏ i, ∏ j, (1 - Polynomial.C (α i * β j) * Polynomial.X) =
      (-1) ^ (m * n) * Polynomial.resultant
        (∏ i, (1 - Polynomial.C (Polynomial.C (α i)) * Polynomial.X))
        (∏ j, (Polynomial.X - Polynomial.C (Polynomial.C (β j) * Polynomial.X))) m n := by
  let f : K[X][X] := ∏ i, (1 - C (C (α i)) * X)
  have hlin : ∀ i : Fin m, (1 - C (C (α i)) * X : K[X][X]).natDegree ≤ 1 := fun i =>
    (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hf : f.natDegree ≤ m := by
    apply (natDegree_prod_le Finset.univ (fun i ↦ (1 - C (C (α i)) * X : K[X][X]))).trans
    calc ∑ i : Fin m, (1 - C (C (α i)) * X : K[X][X]).natDegree
        ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => hlin i
      _ = m := by simp
  let g (j : Fin n) : K[X][X] := X - C (C (β j) * X)
  have hg : (∏ j, g j).natDegree = n := by
    simp only [g, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  -- Evaluate the reversed resultant at the roots of the monic linear factors.
  have hres := resultant_prod_left Finset.univ g f m (by simp [g, -map_mul]) hf
  rw [hg] at hres
  simp only [g, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hf] at hres
  rw [Nat.mul_comm m n, ← resultant_comm, hres, Finset.prod_comm]
  simp only [f, eval_prod, eval_sub, eval_one, eval_mul, eval_X, eval_C, map_mul, mul_assoc]

end MetaMathlibExt
