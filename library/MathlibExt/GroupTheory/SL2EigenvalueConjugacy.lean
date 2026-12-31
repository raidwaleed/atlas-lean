/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Normal subgroups of `SL₂` contain all matrices with given eigenvalues

If a normal subgroup `N` of `SL₂(F)` contains one matrix whose characteristic
polynomial is `(X - s)(X - s⁻¹)` with `s ≠ s⁻¹`, then `N` contains every
matrix with those eigenvalues. The reason is conjugacy: such a matrix is
conjugate in `SL₂(F)` to the diagonal matrix `diag(s, s⁻¹)`, so any two
matrices with the same eigenvalues are conjugate to each other, and a normal
subgroup is closed under conjugation.

Source: `v1/Atlas/AlgebraNotes/code/SimpleGroups.lean` (the `SL2`
definitions and the three `sl2_*` theorems; the rest of that file, including
the `SU₂` simplicity material and the unproved `det_exp`, is not ported).
-/

@[expose] public section

namespace SL2

variable {F : Type*} [Field F]

/-- **Elements of $\mathrm{SL}_2(F)$ with eigenvalues $s$ and $s^{-1}$.** Let $F$ be a field and
let $s \in F$. A matrix $M \in \mathrm{SL}_2(F)$ has eigenvalues $s$ and $s^{-1}$ if its
characteristic polynomial is $(X - s)(X - s^{-1})$. -/
def HasEigenvalues (M : Matrix.SpecialLinearGroup (Fin 2) F) (s : F) : Prop :=
  (↑M : Matrix (Fin 2) (Fin 2) F).charpoly =
    (Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C s⁻¹)

/-- **Conjugacy to $\operatorname{diag}(s, s^{-1})$ in terms of a conjugator.** Let $F$ be a field,
let $s \in F$ with $s \ne 0$, and let $M \in \mathrm{SL}_2(F)$. Then $M$ is conjugate in
$\mathrm{SL}_2(F)$ to the diagonal matrix $\operatorname{diag}(s, s^{-1})$ if and only if there is
$P \in \mathrm{SL}_2(F)$ such that the matrix $P M P^{-1}$ equals
$\operatorname{diag}(s, s^{-1})$. -/
theorem isConj_diag2_iff (M : Matrix.SpecialLinearGroup (Fin 2) F)
    (s : F) (hs0 : s ≠ 0) :
    IsConj M (Matrix.SpecialLinearGroup.diag2 s hs0) ↔
      ∃ P : Matrix.SpecialLinearGroup (Fin 2) F,
        (P * M * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1 =
          Matrix.diagonal ![s, s⁻¹] := by
  have hdiag : (Matrix.SpecialLinearGroup.diag2 s hs0).1 =
      Matrix.diagonal ![s, s⁻¹] := by
    rw [Matrix.SpecialLinearGroup.diag2_coe']
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [isConj_iff, ← hdiag]
  exact exists_congr fun P => Subtype.ext_iff

/-- **Conjugates of $\operatorname{diag}(s, s^{-1})$ lie in the same normal subgroups of
$\mathrm{SL}_2(F)$.** Let $F$ be a field, let $N$ be a normal subgroup of $\mathrm{SL}_2(F)$, and
let $s \in F$. Suppose $N$ contains a matrix $B$ for which some $P \in \mathrm{SL}_2(F)$ makes the
matrix $P B P^{-1}$ equal to the diagonal matrix $\operatorname{diag}(s, s^{-1})$. Then $N$
contains every $Q \in \mathrm{SL}_2(F)$ for which some $P \in \mathrm{SL}_2(F)$ makes $P Q P^{-1}$
equal to $\operatorname{diag}(s, s^{-1})$.

The two matrices are conjugate to each other, via the diagonal matrix, and a normal subgroup is
closed under conjugation. -/
theorem normal_subgroup_contains_all_conj_to_diag
    (N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    (hN : N.Normal) (s : F)
    (B : Matrix.SpecialLinearGroup (Fin 2) F) (hB : B ∈ N)
    (hBdiag : ∃ P : Matrix.SpecialLinearGroup (Fin 2) F,
      (P * B * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1 =
        Matrix.diagonal ![s, s⁻¹])
    (Q : Matrix.SpecialLinearGroup (Fin 2) F)
    (hQdiag : ∃ P : Matrix.SpecialLinearGroup (Fin 2) F,
      (P * Q * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1 =
        Matrix.diagonal ![s, s⁻¹]) :
    Q ∈ N := by
  obtain ⟨PB, hPB⟩ := hBdiag
  obtain ⟨PQ, hPQ⟩ := hQdiag
  have hBconj : IsConj B (PB * B * PB⁻¹) := isConj_iff.mpr ⟨PB, rfl⟩
  have hQconj : IsConj Q (PB * B * PB⁻¹) :=
    isConj_iff.mpr ⟨PQ, Subtype.ext (hPQ.trans hPB.symm)⟩
  obtain ⟨P, rfl⟩ := isConj_iff.mp (hBconj.trans hQconj.symm)
  exact hN.conj_mem B hB P

open Polynomial Module.End in
/-- **Distinct eigenvalues give conjugacy to $\operatorname{diag}(s, s^{-1})$ in
$\mathrm{SL}_2(F)$.** Let $F$ be a field and let $s \in F$ with $s \ne s^{-1}$ and $s \ne 0$. If
$M \in \mathrm{SL}_2(F)$ has eigenvalues $s$ and $s^{-1}$, that is, characteristic polynomial
$(X - s)(X - s^{-1})$, then $M$ is conjugate in $\mathrm{SL}_2(F)$ to the diagonal matrix
$\operatorname{diag}(s, s^{-1})$.

The proof builds the conjugating matrix from eigenvectors for $s$ and $s^{-1}$: distinct
eigenvalues give linearly independent eigenvectors, so the matrix of eigenvectors has nonzero
determinant, and rescaling its first column makes the determinant $1$. -/
theorem eigenvalues_implies_isConj_diag2 (s : F) (hs : s ≠ s⁻¹)
    (M : Matrix.SpecialLinearGroup (Fin 2) F) (hM : HasEigenvalues M s)
    (hs0 : s ≠ 0) : IsConj M (Matrix.SpecialLinearGroup.diag2 s hs0) := by
  have hev (t : F) (ht : IsRoot ((X - C s) * (X - C s⁻¹)) t) :
      ∃ v, HasEigenvector (Matrix.toLin' M.1) t v := by
    refine HasEigenvalue.exists_hasEigenvector ?_
    rwa [hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hM]
  obtain ⟨v, hv⟩ := hev s (by simp [IsRoot])
  obtain ⟨w, hw⟩ := hev s⁻¹ (by simp [IsRoot])
  -- eigenvectors for the distinct eigenvalues `s` and `s⁻¹` are linearly independent
  have hd : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
    have hli := eigenvectors_linearIndependent' (Matrix.toLin' M.1) ![s, s⁻¹]
      (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all) ![v, w]
      (by intro i; fin_cases i <;> assumption)
    simpa [Matrix.det_fin_two] using ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of ![v, w])).mp hli)).ne_zero
  have hv' (i) := congrFun hv.apply_eq_smul i
  have hw' (i) := congrFun hw.apply_eq_smul i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_two] at hv' hw'
  -- the matrix with columns `v` and `w`, the first rescaled to make the determinant `1`
  let Q : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨!![(v 0 * w 1 - v 1 * w 0)⁻¹ * v 0, w 0; (v 0 * w 1 - v 1 * w 0)⁻¹ * v 1, w 1], by
      rw [Matrix.det_fin_two_of]; field_simp⟩
  refine isConj_iff.mpr ⟨Q⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  change M.1 * Q.1 = Q.1 * (Matrix.SpecialLinearGroup.diag2 s hs0).1
  rw [Matrix.SpecialLinearGroup.diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (v 0 * w 1 - v 1 * w 0)⁻¹ * hv' 0
  · linear_combination hw' 0
  · linear_combination (v 0 * w 1 - v 1 * w 0)⁻¹ * hv' 1
  · linear_combination hw' 1

/-- **Diagonalizing elements of $\mathrm{SL}_2(F)$ with distinct eigenvalues.** Let $F$ be a field,
let $s \in F$ with $s \ne s^{-1}$, and let $M \in \mathrm{SL}_2(F)$ have eigenvalues $s$ and
$s^{-1}$, that is, characteristic polynomial $(X - s)(X - s^{-1})$. Then there is
$P \in \mathrm{SL}_2(F)$ such that the matrix $P M P^{-1}$ equals the diagonal matrix
$\operatorname{diag}(s, s^{-1})$. -/
theorem eigenvalues_implies_conj_to_diag (s : F) (hs : s ≠ s⁻¹)
    (M : Matrix.SpecialLinearGroup (Fin 2) F) (hM : HasEigenvalues M s) :
    ∃ P : Matrix.SpecialLinearGroup (Fin 2) F,
      (P * M * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1 =
        Matrix.diagonal ![s, s⁻¹] := by
  have hs0 : s ≠ 0 := fun h => hs (by simp [h])
  exact (isConj_diag2_iff M s hs0).mp
    (eigenvalues_implies_isConj_diag2 s hs M hM hs0)

/-- **Matrices with the same distinct eigenvalues lie in the same normal subgroups of
$\mathrm{SL}_2(F)$.** Let $F$ be a field, let $N$ be a normal subgroup of $\mathrm{SL}_2(F)$, and
let $s \in F$ with $s \ne s^{-1}$. If $N$ contains a matrix with eigenvalues $s$ and $s^{-1}$, then
$N$ contains every matrix in $\mathrm{SL}_2(F)$ with eigenvalues $s$ and $s^{-1}$. -/
theorem normal_contains_all_with_eigenvalues
    (N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    (hN : N.Normal) (s : F) (hs : s ≠ s⁻¹)
    (B : Matrix.SpecialLinearGroup (Fin 2) F) (hB : B ∈ N)
    (hBeig : HasEigenvalues B s)
    (Q : Matrix.SpecialLinearGroup (Fin 2) F)
    (hQeig : HasEigenvalues Q s) :
    Q ∈ N :=
  normal_subgroup_contains_all_conj_to_diag N hN s B hB
    (eigenvalues_implies_conj_to_diag s hs B hBeig) Q
    (eigenvalues_implies_conj_to_diag s hs Q hQeig)

end SL2
