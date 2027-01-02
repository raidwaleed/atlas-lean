/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGCosimplicialResolution
import MathlibExt.CategoryTheory.DGFrameMappingKan

/-! # The augmentation and the boundary of a resolved DG category -/

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGFibrations
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open scoped Simplicial

-- The single object of the zero DG category is represented already in degree zero.
example : Nonempty ((dg_cosimplicial_resolution ℤ (zeroDGCat ℤ)).diagram.obj ⦋0⦌).carrier := by
  let R := dg_cosimplicial_resolution ℤ (zeroDGCat ℤ)
  obtain ⟨x, _⟩ := (isQuasiEquivalence_iff.mp (R.augmentation_weak ⦋0⦌)).2 PUnit.unit
  exact ⟨x⟩

-- Either endpoint of a resolved edge has the same augmentation as the edge.
example (T : DGCat ℤ) (i : Fin 2) :
    let R := dg_cosimplicial_resolution ℤ T
    R.diagram.map (SimplexCategory.δ i) ≫ R.augmentation.app ⦋1⦌ = R.augmentation.app ⦋0⦌ := by
  let R := dg_cosimplicial_resolution ℤ T
  exact (R.augmentation.naturality (SimplexCategory.δ i)).trans (Category.comp_id _)

-- A prescribed map on the whole boundary of a triangle extends over a trivial fibration.
example (T E F : DGCat ℤ) (p : E ⟶ F) (hp : IsTrivialFibration p) :
    let R := dg_cosimplicial_resolution ℤ T
    let L := R.latching ⦋2⦌
    let i := L.isColimit.desc (latchingCocone R.diagram ⦋2⦌)
    ∀ (a : L.cocone.pt ⟶ E) (b : R.diagram.obj ⦋2⦌ ⟶ F), a ≫ p = i ≫ b →
      ∃ l : R.diagram.obj ⦋2⦌ ⟶ E, i ≫ l = a ∧ l ≫ p = b :=
  (dg_cosimplicial_resolution ℤ T).reedy_cofibrant ⦋2⦌ E F p hp
