/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGModuleBiproductLift

/-! The specified projections recover both input maps at each object. -/

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

example {k : Type*} [Field k] (C : DGCat k) (M N V : RightModule k C)
    (Q : ModuleBiproductModel M N) (a : V ⟶ M) (b : V ⟶ N) (x : Cᵒᵖ) :
    let L := dg_diagram_biproduct_lift k C M N V Q a b
    moduleComponent (L.map ≫ Q.fst) x = moduleComponent a x ∧
      moduleComponent (L.map ≫ Q.snd) x = moduleComponent b x := by
  simp only [moduleComponent_comp, Q.fst_eq, Q.snd_eq, ← Category.assoc,
    ModuleBiproductLiftModel.normalized, biprod.lift_fst, biprod.lift_snd, and_self]
