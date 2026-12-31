/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleUniversalConeModels

/-!
# Lifts to biproducts of right DG modules

At each object, the specified biproduct isomorphism identifies the lift of two module maps
with the biproduct lift of their cochain maps.
-/

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

open CategoryTheory CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open CochainComplex.HomComplex

universe u

/-- Native lift to a module biproduct is fixed on both projections. -/
public noncomputable def dg_diagram_biproduct_lift (k : Type u) [Field k] (C : DGCat k)
    (M N V : RightModule k C) (Q : ModuleBiproductModel M N) (a : V ⟶ M) (b : V ⟶ N) :
    ModuleBiproductLiftModel Q a b := by
  let e := DGFunctor.homEquivDGCycles k V Q.module
  refine ⟨e.symm (e (a ≫ Q.inl) + e (b ≫ Q.inr)), fun x ↦ ?_⟩
  have component_add (f g : V ⟶ Q.module) :
      moduleComponent (e.symm (e f + e g)) x = moduleComponent f x + moduleComponent g x := by
    ext1 i
    simp only [e, moduleComponent, Cocycle.homOf, Cocycle.mk, DGNatTrans.dgApp_eq_dgClosedHom,
      ← DGFunctor.dgApp_homEquivDGCycles_apply, Equiv.apply_symm_apply, Submodule.coe_add, map_add]
    rfl
  simp only [component_add, moduleComponent_comp, Preadditive.add_comp, Category.assoc,
    Q.inl_eq, Q.inr_eq, biprod.lift_eq]

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
