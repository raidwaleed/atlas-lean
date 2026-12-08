/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140Complete

namespace MathlibExtTest.LinearAlgebra.TyaglovSignPatternAIM140Complete

open Polynomial
open MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140Wanted

/-- Positive test (`n = 2`): realizes `X^2 - 3X + 5` (nonzero coefficients, non-real roots) as the
characteristic polynomial of a `2 × 2` real matrix with Tyaglov's sign pattern `S_2`. -/
example :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, SignType.sign (A i j) = tyaglovPattern 2 i j) ∧
        A.charpoly = Polynomial.X ^ 2 - 3 * Polynomial.X + 5 := by
  let q : Polynomial ℝ := Polynomial.X ^ 2 - 3 * Polynomial.X + 5
  have hlow : (-3 * Polynomial.X + (5 : Polynomial ℝ)).natDegree <
      ((Polynomial.X : Polynomial ℝ) ^ 2).natDegree := by
    have h1 : (-3 * Polynomial.X + (5 : Polynomial ℝ)).natDegree ≤ 1 := by
      refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
      · exact le_trans Polynomial.natDegree_mul_le (by simp)
      · simp
    have h2 : ((Polynomial.X : Polynomial ℝ) ^ 2).natDegree = 2 := by simp
    omega
  have hq : q = Polynomial.X ^ 2 + (-3 * Polynomial.X + 5) := by simp only [q]; ring
  have hdeg : q.natDegree = 2 := by
    rw [hq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlow]
    simp
  have hmonic : q.Monic := by
    rw [hq]
    exact (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hlow)
  exact tyaglovPatternSpectrallyArbitrary_holds 2 (by omega) q hmonic hdeg

/-- Positive test (`n = 3`): realizes `X^3 + 2X^2 - X + 7` as the characteristic polynomial of a
`3 × 3` real matrix with Tyaglov's sign pattern `S_3`. -/
example :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, SignType.sign (A i j) = tyaglovPattern 3 i j) ∧
        A.charpoly = Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - Polynomial.X + 7 := by
  let q : Polynomial ℝ := Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - Polynomial.X + 7
  have hlow : (2 * Polynomial.X ^ 2 - Polynomial.X + (7 : Polynomial ℝ)).natDegree <
      ((Polynomial.X : Polynomial ℝ) ^ 3).natDegree := by
    have h1 : (2 * Polynomial.X ^ 2 - Polynomial.X + (7 : Polynomial ℝ)).natDegree ≤ 2 := by
      refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
      · exact le_trans (Polynomial.natDegree_sub_le (2 * (Polynomial.X : Polynomial ℝ) ^ 2)
          Polynomial.X) (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
      · simp
    have h2 : ((Polynomial.X : Polynomial ℝ) ^ 3).natDegree = 3 := by simp
    omega
  have hq : q = Polynomial.X ^ 3 + (2 * Polynomial.X ^ 2 - Polynomial.X + 7) := by
    simp only [q]; ring
  have hdeg : q.natDegree = 3 := by
    rw [hq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlow]
    simp
  have hmonic : q.Monic := by
    rw [hq]
    exact (Polynomial.monic_X_pow 3).add_of_left (Polynomial.degree_lt_degree hlow)
  exact tyaglovPatternSpectrallyArbitrary_holds 3 (by omega) q hmonic hdeg

/-- Negative boundary test (`n = 1`, dropping `2 ≤ n`): the monic degree-`1` polynomial `X + 1`
satisfies all other hypotheses (`Monic`, `natDegree = 1`), yet cannot be realized by any `1 × 1`
matrix with sign pattern `tyaglovPattern 1`, because `tyaglovPattern 1 0 0 = 1` forces `A 0 0 > 0`
and hence `(A.charpoly).coeff 0 = -A 0 0 < 0 ≠ 1`. -/
example :
    ¬ ∃ A : Matrix (Fin 1) (Fin 1) ℝ,
      (∀ i j, SignType.sign (A i j) = tyaglovPattern 1 i j) ∧
        A.charpoly = Polynomial.X + 1 := by
  rintro ⟨A, hsign, hcp⟩
  have hpos : 0 < A 0 0 := by
    have h1 : SignType.sign (A 0 0) = 1 := by
      simpa [tyaglovPattern] using hsign 0 0
    exact sign_eq_one_iff.mp h1
  have h0 : A.charpoly.coeff 0 = 1 := by
    rw [hcp]
    simp
  have hcp_val : A.charpoly = Polynomial.X - Polynomial.C (A 0 0) := by
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix_apply_eq]
  rw [hcp_val] at h0
  simp at h0
  linarith

end MathlibExtTest.LinearAlgebra.TyaglovSignPatternAIM140Complete
