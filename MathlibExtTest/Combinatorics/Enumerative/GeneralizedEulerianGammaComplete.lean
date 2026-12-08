/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.GeneralizedEulerianGammaComplete
import Mathlib.Tactic.NormNum

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.GeneralizedEulerianGammaComplete

/-- Positive test: `generalizedEulerianP_gamma_eq` holds for `n = 3` at `q = 2, t = 3, x = 1, y = 2`
(`x ≠ y`), giving the gamma expansion and the double-sum polynomial form. -/
example :
    generalizedEulerianP 2 3 1 2 3 =
      ∑ k ∈ Finset.range (3 / 2 + 1),
        (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin 3) ↦
            excedanceCount 3 w = k ∧ doubleExcedanceCount w = 0),
          (2 : ℚ) ^ cycleQuotientCount w * (3 : ℚ) ^ Fintype.card (Function.fixedPoints w)) *
        (1 : ℚ) ^ k * (2 : ℚ) ^ k * (1 + 2 : ℚ) ^ (3 - 2 * k) :=
  (generalizedEulerianP_gamma_eq 3).1 2 3 1 2 (by norm_num)

/-- Positive test: the second part of `generalizedEulerianP_gamma_eq` expresses `γ_{n, k}(q, t)`
as a polynomial in `q, t` with nonnegative integer coefficients. -/
example (n k : ℕ) (q t : ℚ) :
    ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
        excedanceCount n w = k ∧ doubleExcedanceCount w = 0),
      q ^ cycleQuotientCount w * t ^ Fintype.card (Function.fixedPoints w) =
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      ((Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ excedanceCount n w = k ∧
          doubleExcedanceCount w = 0 ∧
            cycleQuotientCount w = i ∧ Fintype.card (Function.fixedPoints w) = j)).card : ℚ) *
        q ^ i * t ^ j :=
  (generalizedEulerianP_gamma_eq n).2 k q t

/-- Genuine negative boundary test: the `doubleExcedanceCount w = 0` restriction is essential —
in `S_3`, the 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` has `1` as a double excedance (`w⁻¹ 1 = 0 < 1 < 2 = w 1`),
so `doubleExcedanceCount w ≠ 0` and it is genuinely excluded from the gamma-coefficient sum. -/
example : ∃ w : Equiv.Perm (Fin 3), doubleExcedanceCount w ≠ 0 := by
  let w : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  refine ⟨w, ?_⟩
  have h1 : (1 : Fin 3) ∈ Finset.univ.filter (fun i : Fin 3 ↦ w⁻¹ i < i ∧ i < w i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
    decide
  exact Finset.card_ne_zero_of_mem h1

end MathlibExtTest.Combinatorics.Enumerative.GeneralizedEulerianGammaComplete
