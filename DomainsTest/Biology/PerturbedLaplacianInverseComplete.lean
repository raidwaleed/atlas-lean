/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PerturbedLaplacianInverseComplete
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for perturbed directed Laplacian inverse nonpositivity -/

namespace DomainsTest.Biology.PerturbedLaplacianInverseComplete

open Matrix ProbabilityTheory MathlibExt.Biology.Dynamics.SystemsBiology
open WantedExt.Biology.PerturbedLaplacianInverseWanted

/-- Concrete strongly connected 2×2 Laplacian (`L i j = if i = j then -1 else 1`) with nonnegative
perturbation (`δ 0 = 1, δ 1 = 0`) gives `P = L - diagonal δ` (`det P = 1`), whose inverse is
strictly negative everywhere and admits both a perturbation extension and cofactor completions. -/
example :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then -1 else 1
    let δ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := L - diagonal δ
    (∀ i j, (P⁻¹) i j < 0) ∧
      (∃ K : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ, IsPerturbationExtension P K) := by
  intro L δ P
  have hL : IsRateMatrix Lᵀ := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
    · simp only [Fin.sum_univ_two, Matrix.transpose_apply]
      fin_cases i <;> (simp only [L, Matrix.of_apply]; norm_num)
  have hirr : IsIrreducible Lᵀ := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨by decide, by rw [Matrix.transpose_apply]; simp [L]⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by rw [Matrix.transpose_apply]; simp [L]⟩
    · exact Relation.ReflTransGen.refl
  have hδ : ∀ i, 0 ≤ δ i := fun i => by fin_cases i <;> simp [δ]
  have hdet : P.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [P, Matrix.sub_apply, Matrix.diagonal_apply, L, δ, Matrix.of_apply]
    norm_num
  have hunit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (by rw [hdet]; exact isUnit_one)
  have h := inverse_nonpos L P δ hL hδ rfl hunit
  rcases h.2 hirr with ⟨hK, hstrict⟩
  exact ⟨fun i j => (hstrict i j).2.1, hK⟩

/-- Negative boundary test: dropping `∀ i, 0 ≤ δ i` with `δ 0 = -2, δ 1 = 0` on the same 2×2
Laplacian gives nonsingular `P = L - diagonal δ` (`det P = -2`), whose inverse has
`(P⁻¹) 0 0 = 1/2 > 0`, refuting entrywise nonpositivity. -/
example :
    ∃ (L P : Matrix (Fin 2) (Fin 2) ℝ) (δ : Fin 2 → ℝ),
      IsRateMatrix Lᵀ ∧ P = L - diagonal δ ∧ IsUnit P ∧ ¬ (∀ i j, (P⁻¹) i j ≤ 0) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then -1 else 1
  let δ : Fin 2 → ℝ := fun i => if i = 0 then -2 else 0
  let P : Matrix (Fin 2) (Fin 2) ℝ := L - diagonal δ
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
    if i = 1 ∧ j = 1 then -(1 / 2) else 1 / 2
  have hL : IsRateMatrix Lᵀ := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
    · simp only [Fin.sum_univ_two, Matrix.transpose_apply]
      fin_cases i <;> (simp only [L, Matrix.of_apply]; norm_num)
  have hdet : P.det = -2 := by
    rw [Matrix.det_fin_two]
    simp only [P, Matrix.sub_apply, Matrix.diagonal_apply, L, δ, Matrix.of_apply]
    norm_num
  have hunit : IsUnit P :=
    (Matrix.isUnit_iff_isUnit_det P).mpr (by rw [hdet]; exact Ne.isUnit (by norm_num))
  have hinv : P⁻¹ = Q := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, P, Matrix.sub_apply,
      Matrix.diagonal_apply, L, δ, Q, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨L, P, δ, hL, rfl, hunit, fun hall => ?_⟩
  have h00 := hall 0 0
  rw [hinv] at h00
  simp only [Q, Matrix.of_apply] at h00
  norm_num at h00

end DomainsTest.Biology.PerturbedLaplacianInverseComplete
