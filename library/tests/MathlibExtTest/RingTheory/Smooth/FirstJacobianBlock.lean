/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Smooth.FirstJacobianBlock

/-! # Ordered smooth presentations with zero and one equation -/

open Algebra MvPolynomial

variable (R : Type*) [CommRing R]

example (n : ℕ) : IsStandardSmooth R (MvPolynomial (Fin n) R) := by
  let f : Fin 0 → MvPolynomial (Fin n) R := Fin.elim0
  obtain ⟨hf, ⟨e⟩⟩ := IsStandardSmoothPresentation.empty f
  exact IsStandardSmooth.iff_exists_firstJacobianBlock.mpr ⟨n, 0, _, f, hf, ⟨e.symm⟩⟩

-- The first partial is X₁, which becomes invertible modulo X₀ X₁ - 1.
example : let f := fun _ : Fin 1 => (X 0 * X 1 - 1 : MvPolynomial (Fin 2) R)
    IsStandardSmooth R (MvPolynomial (Fin 2) R ⧸ Ideal.span (Set.range f)) := by
  intro f
  refine IsStandardSmooth.iff_exists_firstJacobianBlock.mpr
    ⟨2, 1, by decide, f, ?_, ⟨AlgEquiv.refl⟩⟩
  unfold IsStandardSmoothPresentation
  rw [Matrix.det_unique, Matrix.of_apply, Fin.default_eq_zero, Fin.castLE_zero]
  have h : pderiv 0 (f 0) = X 1 := by
    simp [f, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have he : Ideal.Quotient.mk (Ideal.span (Set.range f)) (X 0 * X 1) = 1 := by
    rw [Ideal.Quotient.mk_eq_one_iff_sub_mem]
    exact Ideal.subset_span ⟨0, rfl⟩
  rw [h]
  apply isUnit_of_mul_isUnit_right (x := Ideal.Quotient.mk (Ideal.span (Set.range f)) (X 0))
  rw [← map_mul, he]
  exact isUnit_one
