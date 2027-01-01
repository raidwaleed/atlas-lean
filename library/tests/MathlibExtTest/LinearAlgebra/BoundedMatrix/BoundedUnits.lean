/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.BoundedMatrix.BoundedUnits
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Tests: bounded invertible matrices over products of the line
-/

open MathlibExt.LinearAlgebra.BoundedMatrix

namespace MathlibExtTest.LinearAlgebra.BoundedMatrix.BoundedUnits

/-- Over a point, every finite idempotent integer matrix is stably conjugate to a coordinate
projection. -/
example : IdempotentsStablyTrivial Unit ℤ := idempotents_tower 0 0

/-- Every bounded integer unit over a locally finite family in the plane is stably monomial. -/
example : UnitsStablyMonomial ((Unit × ℝ) × ℝ) ℤ := units_tower 1

/-- Over a point, the rational matrix `[2]` is a bounded unit but is not stably monomial:
its determinant is not a sign. -/
example : ¬ UnitsStablyMonomial Unit ℚ := by
  classical
  have key {J : Type} [Fintype J] (_ : DecidableEq J) {p : J → Unit} {M : Matrix J J ℚ}
      (h : IsElementaryProduct p M) : M.det = 1 := by
    induction h with
    | one => exact Matrix.det_one
    | @mul A B hA _ ih =>
      have h1 : bmul A B = A * B := by
        ext i m
        rw [Matrix.mul_apply]
        exact finsum_eq_sum_of_fintype _
      rw [h1, Matrix.det_mul, ih, mul_one]
      obtain ⟨-, S, hS⟩ := hA
      have h2 (i k : J) (hik : A i k ≠ (1 : Matrix J J ℚ) i k) : i ∈ S ∧ k ∉ S :=
        hS i k (sub_ne_zero.2 hik)
      have h3 : A.BlockTriangular fun i ↦ if i ∈ S then 0 else 1 := by
        intro i k hik
        by_contra h
        have h4 : i ≠ k := by rintro rfl; exact lt_irrefl _ hik
        have h5 := h2 i k (by rwa [Matrix.one_apply_ne h4])
        simp [h5.1, h5.2] at hik
      rw [h3.det]
      refine Finset.prod_eq_one fun c _ ↦ ?_
      rw [show A.toSquareBlock _ c = 1 from ?_, Matrix.det_one]
      ext ⟨i, hi⟩ ⟨k, hk⟩
      by_contra h
      have h4 := h2 i k fun h5 ↦ h (by
        rw [Matrix.toSquareBlock_def, Matrix.toBlock_apply, h5]
        simp [Matrix.one_apply])
      rw [← hk] at hi
      simp [h4.1, h4.2] at hi
  have hdet {κ : Type} [Fintype κ] [DecidableEq κ] (i : DecidableEq (Unit ⊕ κ))
      (σ : Equiv.Perm (Unit ⊕ κ)) :
      ((stabilize (.of fun _ _ ↦ 2 : Matrix Unit Unit ℚ) κ).submatrix id σ).det ≠ 1 := by
    obtain rfl : i = instDecidableEqSum := Subsingleton.elim _ _
    rw [Matrix.det_permute', stabilize, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
      Matrix.det_unique, Matrix.of_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  intro h
  obtain ⟨κ, q, σ, d, hq, -, hE⟩ := h Unit id (.of fun _ _ ↦ 2) (fun _ _ ↦ Set.toFinite _)
    ⟨⟨0, fun _ _ _ ↦ (dist_self ()).le⟩, .of fun _ _ ↦ 1 / 2, ⟨0, fun _ _ _ ↦ (dist_self ()).le⟩,
      by ext; exact (finsum_eq_sum_of_fintype _).trans (by simp),
      by ext; exact (finsum_eq_sum_of_fintype _).trans (by simp)⟩
  have : Finite κ := Set.finite_univ_iff.1 ((hq () 0).subset fun k _ ↦ (dist_self ()).le)
  have := Fintype.ofFinite κ
  exact hdet _ σ (key _ hE)

end MathlibExtTest.LinearAlgebra.BoundedMatrix.BoundedUnits
