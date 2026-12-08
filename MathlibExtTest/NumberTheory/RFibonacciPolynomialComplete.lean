/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.RFibonacciPolynomialComplete

/-!
# Tests for `MathlibExt.NumberTheory.RFibonacciPolynomialComplete`

Positive nonzero instantiations for both `r = 1` (empty `β`) and `r = 2` (nonempty `β`), plus a
genuine negative boundary test showing that `hα : α ≠ 0` is necessary (`r = 2`, `y = 0`, `α = 0`,
`s = x = 1`, `n = 0`).
-/

namespace MathlibExtTest.NumberTheory.RFibonacciPolynomialComplete

open MetaMathlibExt Polynomial

/-- Positive nonzero test for `r = 1`, `s = 2`, `x = 2`, `y = -1`, `α = 1`, `n = 4`:
`t^2 - 2t + 1 = (t - 1)^2` and `V^(1,2)_4(2, -1) = -1`. -/
example :
    let β : Fin 0 → ℚ := Fin.elim0
    rLucasPolynomial 1 2 (2 : ℚ) (-1) 4 =
      (1 : ℚ) ^ (4 + 1 - 1) / (∏ k : Fin 0, (X - C (β k))).eval 1 *
        ((4 : ℚ) * ((1 - 2) / 1) + (1 + 2 / 1) - 1 * ((1 - 2) / 1) *
          (derivative (∏ k : Fin 0, (X - C (β k)))).eval 1 /
            (∏ k : Fin 0, (X - C (β k))).eval 1)
      + ∑ k : Fin 0, (β k) ^ 4 * ((2 + 1) * β k - 2 * 2) /
          ((1 + 1) * β k - 1 * 2) := by
  intro β
  refine rLucasPolynomial_eq_of_double_root (K := ℚ) (r := 1) (by omega) 2 2 (-1) 1 (by norm_num)
    β (fun k => k.elim0) (fun k => k.elim0) ?_ 4
  change (X ^ 2 - C (2 : ℚ) * X ^ 1 - C (-1) : ℚ[X]) =
    (X - C 1) ^ 2 * ∏ k : Fin 0, (X - C (β k))
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, map_neg, map_one, map_ofNat,
    sub_neg_eq_add]
  ring

/-- Positive nonzero test for `r = 2`, `s = 1`, `x = 3`, `y = -4`, `α = 2`, `β = fun _ => -1`,
`n = 3`: `t^3 - 3t^2 + 4 = (t - 2)^2 (t + 1)` and `V^(2,1)_3(3, -4) = 19`. -/
example :
    let β : Fin 1 → ℚ := fun _ => -1
    rLucasPolynomial 2 1 (3 : ℚ) (-4) 3 =
      (2 : ℚ) ^ (3 + 2 - 1) / (∏ k : Fin 1, (X - C (β k))).eval 2 *
        ((3 : ℚ) * ((2 - 1) / 2) + (2 + 1 / 2) - 2 * ((2 - 1) / 2) *
          (derivative (∏ k : Fin 1, (X - C (β k)))).eval 2 /
            (∏ k : Fin 1, (X - C (β k))).eval 2)
      + ∑ k : Fin 1, (β k) ^ 3 * ((1 + 1) * β k - 1 * 3) /
          ((2 + 1) * β k - 2 * 3) := by
  intro β
  refine rLucasPolynomial_eq_of_double_root (K := ℚ) (r := 2) (by omega) 1 3 (-4) 2 (by norm_num)
    β (fun i j _ => Fin.ext (by omega)) (fun _ => by norm_num [β]) ?_ 3
  change (X ^ 3 - C (3 : ℚ) * X ^ 2 - C (-4) : ℚ[X]) =
    (X - C 2) ^ 2 * ∏ k : Fin 1, (X - C (β k))
  simp only [β, Fin.prod_univ_one, map_neg, map_one, map_ofNat, sub_neg_eq_add]
  ring

/-- Negative boundary test: dropping only `hα : α ≠ 0` causes the formula to fail.
For `r = 2`, `s = 1`, `x = 1`, `y = 0`, `α = 0`, `β = fun _ => 1`, all other hypotheses hold
(`t^3 - t^2 = t^2 (t - 1)`), while at `n = 0` we have `V^(2,1)_0(1, 0) = 2` and the right-hand
side evaluates to `1 ≠ 2`. -/
example :
    let β : Fin 1 → ℚ := fun _ => 1
    (1 ≤ 2) ∧
    Function.Injective β ∧
    (∀ k : Fin 1, β k ≠ 0) ∧
    ((X ^ (2 + 1) - C (1 : ℚ) * X ^ 2 - C 0 : ℚ[X]) =
      (X - C 0) ^ 2 * ∏ k : Fin 1, (X - C (β k))) ∧
    rLucasPolynomial 2 1 (1 : ℚ) 0 0 ≠
      (0 : ℚ) ^ (0 + 2 - 1) / (∏ k : Fin 1, (X - C (β k))).eval 0 *
        ((0 : ℚ) * ((2 - 1) / 2) + (2 + 1 / 2) - 0 * ((2 - 1) / 2) *
          (derivative (∏ k : Fin 1, (X - C (β k)))).eval 0 /
            (∏ k : Fin 1, (X - C (β k))).eval 0)
      + ∑ k : Fin 1, (β k) ^ 0 * ((1 + 1) * β k - 1 * 1) /
          ((2 + 1) * β k - 2 * 1) := by
  intro β
  refine ⟨by omega, fun i j _ => Fin.ext (by omega), fun _ => by norm_num [β], ?_, ?_⟩
  · simp only [β, Fin.prod_univ_one, map_zero, map_one, one_mul, sub_zero]
    ring
  · rw [rLucasPolynomial_zero]
    simp only [β, Fin.prod_univ_one, Fin.sum_univ_one]
    norm_num

end MathlibExtTest.NumberTheory.RFibonacciPolynomialComplete
