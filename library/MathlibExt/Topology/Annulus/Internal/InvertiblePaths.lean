/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.Collar
public import Mathlib.Analysis.CStarAlgebra.Matrix
import MathlibExt.LinearAlgebra.Basis.OrientationPath
/-!
# Paths of invertible real matrices

Two invertible real matrices whose determinants have the same sign are joined by a path of
invertible matrices. This is the matrix form of
`Module.Basis.orientation_eq_iff_exists_continuous_family`. So every linear automorphism of `ℝⁿ` is
joined by a path of automorphisms to the identity or to the reflection in the first coordinate.
-/

@[expose] public section

open Set Module

namespace MathlibExt.Topology.Annulus.Internal

variable {n : ℕ}

private theorem toMatrix_map_toLinearEquiv (b : Basis (Fin n) ℝ (Fin n → ℝ))
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det) :
    b.toMatrix (b.map (Matrix.toLinearEquiv b M hM)) = M := by
  ext i j
  conv_rhs => rw [← LinearMap.toMatrix_toLin b b M, LinearMap.toMatrix_apply]
  rfl

-- Two real matrices whose determinants have the same sign are joined by a path of invertible
-- matrices.
theorem exists_matrix_path {M N : Matrix (Fin n) (Fin n) ℝ} (h : 0 < M.det * N.det) :
    ∃ γ : ℝ → Matrix (Fin n) (Fin n) ℝ, Continuous γ ∧ γ 0 = M ∧ γ 1 = N ∧
      ∀ t, (γ t).det ≠ 0 := by
  have hM : IsUnit M.det := isUnit_iff_ne_zero.2 (left_ne_zero_of_mul h.ne')
  have hN : IsUnit N.det := isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h.ne')
  let b := Pi.basisFun ℝ (Fin n)
  let bM := b.map (Matrix.toLinearEquiv b M hM)
  let bN := b.map (Matrix.toLinearEquiv b N hN)
  have h1 : bM.orientation = bN.orientation := by
    rw [Basis.orientation_eq_iff_det_pos, Basis.det_apply]
    have h2 : b.toMatrix bM * bM.toMatrix bN = b.toMatrix bN := b.toMatrix_mul_toMatrix bM bN
    have h3 := congrArg Matrix.det h2
    rw [Matrix.det_mul, toMatrix_map_toLinearEquiv b hM, toMatrix_map_toLinearEquiv b hN] at h3
    rw [← h3, ← mul_assoc] at h
    exact pos_of_mul_pos_right h (mul_self_nonneg _)
  obtain ⟨p, hp0, hp1, hp⟩ :=
    (Basis.orientation_eq_iff_exists_continuous_family bM bN).1 h1
  refine ⟨fun t => b.toMatrix (p (projIcc 0 1 zero_le_one t)), ?_, ?_, ?_, fun t => ?_⟩
  · exact (b.continuous_toMatrix.comp (continuous_pi hp)).comp continuous_projIcc
  · simp only [projIcc_left]
    exact (congrArg (fun p => b.toMatrix p) (congrArg DFunLike.coe hp0)).trans
      (toMatrix_map_toLinearEquiv b hM)
  · simp only [projIcc_right]
    exact (congrArg (fun p => b.toMatrix p) (congrArg DFunLike.coe hp1)).trans
      (toMatrix_map_toLinearEquiv b hN)
  · rw [← Basis.det_apply]
    exact (b.isUnit_det _).ne_zero

-- A linear automorphism is joined by a path of invertible matrices to a sign map.
theorem exists_matrix_path_signMap [NeZero n]
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (σ : Bool) (γ : ℝ → Matrix (Fin n) (Fin n) ℝ), Continuous γ ∧
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (γ 0) = A ∧
      (∀ x, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (γ 1) x = signMap σ x) ∧
        ∀ t, (γ t).det ≠ 0 := by
  set L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := L.surjective (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  obtain ⟨N, hN⟩ := L.surjective
    (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : M * N = 1 := by
      refine L.injective ?_
      rw [map_mul, hM, hN, map_one]
      ext x
      simp
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
    exact zero_ne_one h2
  rcases hdet.lt_or_gt with h | h
  · let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun j => if j = 0 then -1 else 1
    have hD : D.det = -1 := by
      rw [Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ 0 fun _ => (-1 : ℝ)]
      simp
    obtain ⟨γ, h1, h2, h3, h4⟩ := exists_matrix_path (M := M) (N := D) (by rw [hD]; linarith)
    refine ⟨false, γ, h1, by rw [h2]; exact hM, fun x => ?_, h4⟩
    rw [h3]
    change _ = reflectFirst x
    rw [reflectFirst_apply]
    ext i
    change (Matrix.mulVec D (WithLp.ofLp x)) i = _
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = 0
    · subst hi
      rw [add_smul_single_apply_zero]
      simp
      ring
    · simp [hi]
  · obtain ⟨γ, h1, h2, h3, h4⟩ := exists_matrix_path (M := M) (N := 1) (by simpa using h)
    exact ⟨true, γ, h1, by rw [h2]; exact hM, fun x => by rw [h3, map_one]; rfl, h4⟩

end MathlibExt.Topology.Annulus.Internal
