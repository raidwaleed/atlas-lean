/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.DavisKahanComplete
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MathlibExtTest.Analysis.DavisKahanComplete

open Matrix
open scoped Matrix.Norms.Frobenius
open WantedExt.Analysis.DavisKahanWanted

private theorem frobNorm_sq_test {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem ev_diag_two (a b : ℝ) (hab : b ≤ a) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
    have hM : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.diagonal_transpose]
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace_fin =
      ![a, b] := by
  intro M hM
  let hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let ev := hsym.eigenvalues finrank_euclideanSpace_fin
  have hchar : M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
    simp [M, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  let u := hsym.eigenvectorBasis finrank_euclideanSpace_fin
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (u j).ofLp i
  have hQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    have h := u.orthonormal
    rw [orthonormal_iff_ite] at h
    have h12 := h j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h12
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    simp only [dotProduct, star_trivial] at h12
    rw [← h12]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hMQ : M * Q = Q * Matrix.diagonal ev := by
    ext i j
    have heig := hsym.apply_eigenvectorBasis finrank_euclideanSpace_fin j
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp i) heig
    change (M *ᵥ (u j).ofLp) i = (ev j • (u j).ofLp) i at hi
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Q, Matrix.of_apply]
    rw [hi, mul_comm]
  have hchar_ev : M.charpoly =
      (Polynomial.X - Polynomial.C (ev 0)) * (Polynomial.X - Polynomial.C (ev 1)) := by
    have hsim : Qᵀ * M * Q = Matrix.diagonal ev := by
      rw [Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
    have h1 : M.charpoly = (Matrix.diagonal ev).charpoly := by
      rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        mul_eq_one_comm.mp hQ, Matrix.one_mul]
    rw [h1, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  have hroots : ({ev 0, ev 1} : Multiset ℝ) = {a, b} := by
    have h1 := congrArg Polynomial.roots (hchar_ev.symm.trans hchar)
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _))] at h1
    simpa [Polynomial.roots_X_sub_C] using h1
  have hanti : ev 1 ≤ ev 0 :=
    hsym.eigenvalues_antitone finrank_euclideanSpace_fin (by decide : (0 : Fin 2) ≤ 1)
  have hmem0 : ev 0 ∈ ({a, b} : Multiset ℝ) := hroots ▸ by simp
  have hma : a ∈ ({ev 0, ev 1} : Multiset ℝ) := hroots.symm ▸ by simp
  simp at hmem0 hma
  have h0 : ev 0 = a := by rcases hmem0 with h | h <;> rcases hma with h' | h' <;> linarith
  have h1 : ev 1 = b := by
    have hsum := congrArg Multiset.sum hroots
    simp at hsum
    linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Positive nonzero test for `davis_kahan_sin_theta_population_gap`:
`S = diag(2, 0)`, `Shat = diag(1, 3)` (`ev = ![2, 0]`, `evhat = ![3, 1]`, `r = s = d = 1`,
`δ = 2`, `V = e_0`, `Vhat = e_1`), verifying both the `sin Θ` bound and orthogonal alignment
bound with strictly nonzero `‖sin Θ‖ > 0` and nonzero `Shat - S`. -/
example :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
    let Shat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0
    let Vhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 1 then 1 else 0
    (‖Matrix.diagonal (fun j : Fin 1 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ≤
      2 * min (√(1 : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
        ‖Shat - S‖ / 2) ∧
    (∃ O : Matrix (Fin 1) (Fin 1) ℝ, O ∈ Matrix.orthogonalGroup (Fin 1) ℝ ∧
      ‖Vhat * O - V‖ ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * min (√(1 : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖) ‖Shat - S‖ / 2) := by
  intro S Shat V Vhat
  have hS : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hShat : Shat.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  let ev := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues finrank_euclideanSpace_fin
  let evhat := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues
    finrank_euclideanSpace_fin
  have hev_val : ev = ![2, 0] := ev_diag_two 2 0 (by norm_num)
  have hevhat_val : evhat = ![3, 1] := by
    let P : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
    have hP : Pᵀ * P = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [P] <;> rfl
    have hsim : Pᵀ * Shat * P = Matrix.diagonal ![3, 1] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [P, Shat] <;> rfl
    have hchar : Shat.charpoly = (Matrix.diagonal ![3, 1]).charpoly := by
      rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        mul_eq_one_comm.mp hP, Matrix.one_mul]
    have hchar_ev : Shat.charpoly =
        (Polynomial.X - Polynomial.C (evhat 0)) * (Polynomial.X - Polynomial.C (evhat 1)) := by
      let hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat
      let u := hsym.eigenvectorBasis finrank_euclideanSpace_fin
      let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (u j).ofLp i
      have hQ : Qᵀ * Q = 1 := by
        ext j₁ j₂
        have h := u.orthonormal
        rw [orthonormal_iff_ite] at h
        have h12 := h j₁ j₂
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h12
        simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
        simp only [dotProduct, star_trivial] at h12
        rw [← h12]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hMQ : Shat * Q = Q * Matrix.diagonal evhat := by
        ext i j
        have heig := hsym.apply_eigenvectorBasis finrank_euclideanSpace_fin j
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp i) heig
        change (Shat *ᵥ (u j).ofLp) i = (evhat j • (u j).ofLp) i at hi
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
        rw [Matrix.mul_diagonal]
        simp only [Matrix.mul_apply, Q, Matrix.of_apply]
        rw [hi, mul_comm]
      have hsim' : Qᵀ * Shat * Q = Matrix.diagonal evhat := by
        rw [Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
      have h1 : Shat.charpoly = (Matrix.diagonal evhat).charpoly := by
        rw [← hsim', Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
          mul_eq_one_comm.mp hQ, Matrix.one_mul]
      rw [h1, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    have hroots : ({evhat 0, evhat 1} : Multiset ℝ) = {3, 1} := by
      have h1 := congrArg Polynomial.roots (hchar_ev.symm.trans hchar)
      rw [Matrix.charpoly_diagonal, Fin.prod_univ_two] at h1
      rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _))] at h1
      simp only [Polynomial.roots_X_sub_C] at h1
      simpa using h1
    have hanti : evhat 1 ≤ evhat 0 :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues_antitone
        finrank_euclideanSpace_fin (by decide : (0 : Fin 2) ≤ 1)
    have hmem0 : evhat 0 ∈ ({3, 1} : Multiset ℝ) := hroots ▸ by simp
    have hma : (3 : ℝ) ∈ ({evhat 0, evhat 1} : Multiset ℝ) := hroots.symm ▸ by simp
    simp at hmem0 hma
    have h0 : evhat 0 = 3 := by rcases hmem0 with h | h <;> rcases hma with h' | h' <;> linarith
    have h1 : evhat 1 = 1 := by
      have hsum := congrArg Multiset.sum hroots
      simp at hsum
      linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply]
  have hVhat : Vhatᵀ * Vhat = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Vhat, Matrix.mul_apply]
  have heigV : ∀ j : Fin 1, S *ᵥ (fun i => V i j) =
      ev ⟨0 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => V i j) := by
    intro j; fin_cases j; ext i; fin_cases i <;>
      simp [S, V, hev_val, Matrix.mulVec, dotProduct]
  have heigVhat : ∀ j : Fin 1, Shat *ᵥ (fun i => Vhat i j) =
      evhat ⟨0 + j.val, by have h1 := j.isLt; omega⟩ • (fun i => Vhat i j) := by
    intro j; fin_cases j; ext i; fin_cases i <;>
      simp [Shat, Vhat, hevhat_val, Matrix.mulVec, dotProduct]
  have hres := davis_kahan_sin_theta_population_gap S Shat hS hShat ev evhat rfl rfl
    1 1 1 le_rfl le_rfl (by omega) rfl 2 (by norm_num)
    (fun h => absurd h (by omega)) (fun _ => by simp [hev_val]) V Vhat hV hVhat heigV heigVhat
  simpa only [Nat.cast_one] using And.intro hres.1 hres.2.1

/-- Negative boundary test: dropping ONLY the eigengap hypothesis `hgap_right` by taking
`S = I₂` (`ev = ![1, 1]`, gap `0 < δ = 1`), `Shat = diag(1, 5/4)`, `V = e_0`, `Vhat = e_1`
satisfies every other hypothesis yet violates the Davis–Kahan bound
(`‖sin Θ‖ = 1 > 2 * (1 / 4) / 1 = 1 / 2`). -/
example :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    let Shat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 5 / 4]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0
    let Vhat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 1 then 1 else 0
    S.IsHermitian ∧ Shat.IsHermitian ∧ Vᵀ * V = 1 ∧ Vhatᵀ * Vhat = 1 ∧
    ¬ (‖Matrix.diagonal (fun j : Fin 1 => Real.sin (Real.arccos
        ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ≤
        2 * min (√(1 : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
          ‖Shat - S‖ / 1) := by
  intro S Shat V Vhat
  have hS : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hShat : Shat.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply]
  have hVhat : Vhatᵀ * Vhat = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Vhat, Matrix.mul_apply]
  refine ⟨hS, hShat, hV, hVhat, ?_⟩
  have hVhatTV : Vhatᵀ * V = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [V, Vhat, Matrix.mul_apply]
  have hsin1 : ‖Matrix.diagonal (fun j : Fin 1 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ = 1 := by
    have hsq : ‖Matrix.diagonal (fun j : Fin 1 => Real.sin (Real.arccos
        ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ^ 2 = 1 := by
      rw [frobNorm_sq_test]
      simp [hVhatTV, Real.arccos_zero, Real.sin_pi_div_two]
    nlinarith [norm_nonneg (Matrix.diagonal (fun j : Fin 1 => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val))))]
  have hfrob : ‖Shat - S‖ = 1 / 4 := by
    have hsq : ‖Shat - S‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [frobNorm_sq_test, Fin.sum_univ_two]
      simp [S, Shat, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg (Shat - S)]
  rw [hsin1, div_one]
  intro hle
  have hmin : min (√(1 : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
      ‖Shat - S‖ ≤ 1 / 4 := (min_le_right _ _).trans_eq hfrob
  linarith

end MathlibExtTest.Analysis.DavisKahanComplete
