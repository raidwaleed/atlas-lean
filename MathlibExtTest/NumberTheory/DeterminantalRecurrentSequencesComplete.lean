/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesComplete

namespace MetaMathlibExt.Test

/-- Positive nonzero tests for `composition_sum_succ_mul_two_zpow` at even (`n = 2`) and odd
(`n = 3`) indices. -/
example :
    ∑ c : Composition 2, ∏ i : Fin c.length,
        ((c.blocksFun i : ℚ) + 1) * (2 : ℚ) ^ ((c.blocksFun i : ℤ) - 2) = 4 := by
  have h := composition_sum_succ_mul_two_zpow 2 (by decide)
  rw [h]
  simp only [show ¬ Odd (2 : ℕ) by decide, ↓reduceIte]
  norm_num [lucasNumber]

example :
    ∑ c : Composition 3, ∏ i : Fin c.length,
        ((c.blocksFun i : ℚ) + 1) * (2 : ℚ) ^ ((c.blocksFun i : ℤ) - 2) = 15 := by
  have h := composition_sum_succ_mul_two_zpow 3 (by decide)
  rw [h]
  simp only [show Odd (3 : ℕ) by decide, ↓reduceIte]
  norm_num [show Nat.fib 4 = 3 by decide]

/-- Positive nonzero test for `gibonacci_mul_add_eq_toeplitzHessenberg_det_iff` at
`y = 0, z = 1, m = 3, k = 1` (with `D = 1`). -/
example :
    ∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
      (1 : ℂ) * (gibonacciNumber 0 1 (n + 3) : ℂ) =
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) * d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0) := by
  rw [gibonacci_mul_add_eq_toeplitzHessenberg_det_iff 0 1 (by decide) (by decide)
    (Or.inr (by decide)) 3 le_rfl 1 one_ne_zero]
  refine ⟨1, by norm_num, ?_⟩
  norm_num [gibonacciNumber]

/-- Positive nonzero test for `gibonacci_mul_add_eq_composition_sum` at
`y = 0, z = 1, ℓ = 1, m = 3, E = 1, n = 2` (yielding `G_5 = F_5 = 5`). -/
example :
    ((lucasNumber 1 : ℂ) * gibonacciNumber 0 1 (1 + 3) -
        2 * (-1) ^ 1 * gibonacciNumber 0 1 3 + 2 * 1) ^ (2 - 1) /
      ((gibonacciNumber 0 1 (1 + 3) : ℂ) ^ ((2 : ℤ) - 2) *
        ((-1) ^ (1 + 1) * (gibonacciNumber 0 1 3 : ℂ) + 1) ^ 2) *
    ∑ c : Composition 2,
      (-((-1) ^ (1 + 1) * (gibonacciNumber 0 1 3 : ℂ) + 1) ^ 2 /
        ((lucasNumber 1 : ℂ) * gibonacciNumber 0 1 (1 + 3) -
          2 * (-1) ^ 1 * gibonacciNumber 0 1 3 + 2 * 1)) ^ (2 - c.length) *
      ∏ i : Fin c.length,
        (1 * (c.blocksFun i : ℂ) - (-1) ^ 1 * gibonacciNumber 0 1 3) = 5 := by
  have h := gibonacci_mul_add_eq_composition_sum 0 1 (by decide) (by decide)
    (Or.inr (by decide)) 1 3 le_rfl 1
    (by
      simp only [show ¬ Even (3 : ℕ) by decide, ↓reduceIte]
      norm_num [gibonacciNumber, lucasNumber])
    (Or.inl (by decide)) 2 (by decide)
  simp only [Nat.cast_ofNat] at h
  rw [← h]
  norm_num [gibonacciNumber]

/-- Negative boundary test for `gibonacci_mul_add_eq_toeplitzHessenberg_det_iff`: dropping
`k ≠ 0` to `k = 0` breaks the equivalence even when all other hypotheses (`y = 0, z = 1, m = 3`)
hold. With `a = b = c = d = 0`, the determinant vanishes for all `n ≥ 1`, yet no `D : ℂ` satisfies
both `D ^ 2 = 1` and `0 = (G_5 + G_3 + 2 * D) / G_4 ^ 2`. -/
example :
    (∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
      (0 : ℂ) * (gibonacciNumber 0 1 (n + 3) : ℂ) =
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) * d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0)) ∧
    ¬ (∃ D : ℂ, D ^ 2 = (-1) ^ 3 * ((0 : ℂ) ^ 2 + 0 * 1 - 1 ^ 2) ∧
        (0 : ℂ) = ((gibonacciNumber 0 1 (3 + 2) : ℂ) + gibonacciNumber 0 1 3 + 2 * D) /
          (gibonacciNumber 0 1 (3 + 1) : ℂ) ^ 2) := by
  constructor
  · refine ⟨0, 0, 0, 0, fun n hn => ?_⟩
    have hzero : (fun i j : Fin n =>
        if (j : ℕ) ≤ (i : ℕ) + 1 then
          (if (i : ℕ) + 1 - (j : ℕ) = 0 then (0 : ℂ)
            else ((0 : ℂ) * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + 0) *
              (0 : ℂ) ^ ((i : ℕ) + 1 - (j : ℕ)))
        else 0) = (0 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      split_ifs <;> simp
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [hzero, Matrix.det_zero, zero_mul]
  · rintro ⟨D, hD, hk0⟩
    norm_num [gibonacciNumber] at hD hk0
    have hDval : D = -7 / 2 := by
      have hnum : (7 : ℂ) + 2 * D = 0 := by
        have h9 : (9 : ℂ) ≠ 0 := by norm_num
        exact (div_eq_zero_iff.mp hk0.symm).resolve_right h9
      linear_combination (1 / 2 : ℂ) * hnum
    rw [hDval] at hD
    norm_num at hD

/-- Negative boundary test for `gibonacci_mul_add_eq_composition_sum`: dropping the hypothesis
`ℓ + 2 ≤ m ∨ G_{ℓ+m} * ((-1)^(ℓ+1) * G_m + E) ≠ 0` at `y = 0, z = 1, ℓ = 1, m = 1, E = -1`
(which still satisfies the `hE` equation `(-1)^2 = 1`) causes the denominator factor `B = 1 + (-1)`
to vanish at `n = 2`, so the RHS evaluates to `0` while the LHS is `G_3 = F_3 = 2 ≠ 0`. -/
example :
    ((-1 : ℂ) ^ 2 = if Even (1 : ℕ) then
        (-1) ^ 1 * (gibonacciNumber 0 1 1 : ℂ) *
          ((gibonacciNumber 0 1 1 : ℂ) - lucasNumber 1 * (0 : ℤ)) + ((0 : ℤ) : ℂ) ^ 2
      else
        (-1) ^ 1 * (gibonacciNumber 0 1 (1 + 1) : ℂ) *
          ((gibonacciNumber 0 1 (1 + 1) : ℂ) - lucasNumber 1 * (1 : ℤ)) + ((1 : ℤ) : ℂ) ^ 2) ∧
    (gibonacciNumber 0 1 (1 * 2 + 1) : ℂ) ≠
      ((lucasNumber 1 : ℂ) * gibonacciNumber 0 1 (1 + 1) -
          2 * (-1) ^ 1 * gibonacciNumber 0 1 1 + 2 * (-1)) ^ (2 - 1) /
        ((gibonacciNumber 0 1 (1 + 1) : ℂ) ^ ((2 : ℤ) - 2) *
          ((-1) ^ (1 + 1) * (gibonacciNumber 0 1 1 : ℂ) + (-1)) ^ 2) *
      ∑ c : Composition 2,
        (-((-1) ^ (1 + 1) * (gibonacciNumber 0 1 1 : ℂ) + (-1)) ^ 2 /
          ((lucasNumber 1 : ℂ) * gibonacciNumber 0 1 (1 + 1) -
            2 * (-1) ^ 1 * gibonacciNumber 0 1 1 + 2 * (-1))) ^ (2 - c.length) *
        ∏ i : Fin c.length,
          ((-1 : ℂ) * (c.blocksFun i : ℂ) - (-1) ^ 1 * gibonacciNumber 0 1 1) := by
  refine ⟨?_, ?_⟩
  · simp only [show ¬ Even (1 : ℕ) by decide, ↓reduceIte]
    norm_num [gibonacciNumber, lucasNumber]
  · norm_num [gibonacciNumber, lucasNumber]

end MetaMathlibExt.Test
