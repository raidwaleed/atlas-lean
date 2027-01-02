/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BoundedAffinePerfectApproximation

/-! # Flat scalar restriction for affine presentations -/

open CategoryTheory MathlibExt.AlgebraicGeometry.ProperComplexFamilySources

universe u

example {A B : CommRingCat.{u}} (α : A ⟶ B) (h : RingHom.Flat α.hom) (n : ℕ) :
    Module.Flat A ((ModuleCat.restrictScalars α.hom).obj (ModuleCat.of B (Fin n → B))) :=
  flat_restrict_of_projective h _

-- A single-term presentation has one resolution working on both sides of the term,
-- with no flatness hypothesis on the testing module.
example {A B : CommRingCat.{u}} {α : A ⟶ B} (h : RingHom.Flat α.hom)
    (V : RelativePerfectComplex α) (e : V.lower = V.upper) :
    ∃ R : PseudoCoherentResolution B V.complex, ∀ (M : ModuleCat.{u} A) (j : ℤ),
      j ≠ V.lower → (restrictedTensorComplex α R M).ExactAt j := by
  obtain ⟨R, hR⟩ := V.exists_resolution_with_bounds h
  exact ⟨R, fun M j hj => hR M j (by omega)⟩
