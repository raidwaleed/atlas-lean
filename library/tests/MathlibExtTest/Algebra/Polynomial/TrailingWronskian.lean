/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.TrailingWronskian

open MathlibExt Polynomial

-- Two independent polynomials admit a normalized pair even in positive characteristic.
example {K : Type*} [Field K] (f : Fin 2 → K[X]) (hf : LinearIndependent K f) :
    ∃ A : Matrix (Fin 2) (Fin 2) K, IsUnit A ∧
      let g := fun j => ∑ k, f k * C (A k j)
      (g 0).natTrailingDegree < (g 1).natTrailingDegree ∧
      (g 0).coeff (g 1).natTrailingDegree = 0 ∧ (g 1).trailingCoeff = 1 := by
  obtain ⟨A, d, hA, hd, _, hp, he⟩ :=
    exists_basis_distinct_least_coefficients_of_pos (by decide) f hf
  refine ⟨A, hA, ?_⟩
  dsimp only
  rw [trailingCoeff, he 0, he 1, hp 1 0, hp 1 1]
  exact ⟨hd (by decide), by simp, by simp⟩

-- With least exponents 2 and 0 in this order, the first coefficient is negative.
example :
    let g : Fin 2 → ℚ[X] := ![X ^ 2, 1 + X]
    let W := (Matrix.of fun i j : Fin 2 => derivative^[i.val] (g j)).det
    W.coeff 0 = 0 ∧ W.coeff 1 = -2 := by
  intro g W
  have h0 : (g 0).natTrailingDegree = 2 := natTrailingDegree_X_pow 2
  have h1 : (g 1).natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (.inr (by simp [g]))
  have hg : ∀ j, g j ≠ 0 := by
    intro j
    fin_cases j
    · exact pow_ne_zero 2 X_ne_zero
    · change g 1 ≠ 0
      exact fun h => (show (g 1).coeff 0 ≠ 0 by simp [g]) (by rw [h, coeff_zero])
  have hd : Function.Injective (fun j => (g j).natTrailingDegree) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1]
  obtain ⟨_, hl, hc, _⟩ := wronskian_lowest_coefficient_of_pos (r := 2) (by decide) g hg hd
  have hi : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hj : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, h0, h1, hi, hj, Finset.prod_empty,
    Finset.prod_singleton, Nat.choose_self] at hl hc
  exact ⟨hl 0 (by decide), hc.trans (by simp [g])⟩
