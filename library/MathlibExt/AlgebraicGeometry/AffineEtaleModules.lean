/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.FreeYoneda
public import MathlibExt.AlgebraicGeometry.AffineEtaleModuleUnit

/-!
# The étale sheaves of modules associated with modules over a ring

Let `J` be the functor which sends a module over a ring `A` to the associated sheaf of modules on
the small étale site of `Spec A`. We show that taking global sections is a left inverse of `J`
(`AffineEtaleModuleSource.sectionsIso`), and that `J` is bijective on morphisms with source `A`
(`AffineEtaleModuleSource.bijective_map`). The second statement uses that `J` sends `A` to the
structure sheaf (`MathlibExt.AlgebraicGeometry.AffineEtaleModuleUnit.unitIso`).
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe u

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

variable (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (A : CommRingCat.{u})

/-- The module of global sections of a sheaf of modules on the small étale site of `Spec A`. -/
noncomputable def etaleGlobalSections : EtaleModules O (Spec A) ⥤ ModuleCat.{u} A :=
  SheafOfModules.evaluation (etaleStructureRing O (Spec A)) (op (Scheme.Etale.mk (𝟙 (Spec A)))) ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom

/-- The global sections of a sheaf of modules on `Spec A` are its value on the largest open set. -/
noncomputable def moduleSpecΓFunctorIso : moduleSpecΓFunctor ≅
    SheafOfModules.evaluation (Spec A).ringCatSheaf (op ⊤) ⋙
      ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom :=
  NatIso.ofComponents (fun M ↦ LinearEquiv.toModuleIso
    (X₁ := (moduleSpecΓFunctor.obj M : ModuleCat.{u} A))
    (X₂ := (SheafOfModules.evaluation (Spec A).ringCatSheaf (op ⊤) ⋙
      ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom).obj M)
    { AddEquiv.refl Γ(M, ⊤) with map_smul' := fun _ _ ↦ rfl }) fun _ ↦ rfl

namespace AffineEtaleModuleSource

variable {O A} (J : AffineEtaleModuleSource O A)

/-- The global sections of the sheaf associated with a module are the module. -/
noncomputable def sectionsIso : 𝟭 (ModuleCat.{u} A) ≅ J.functor ⋙ etaleGlobalSections O A :=
  tilde.toTildeΓNatIso ≪≫ Functor.isoWhiskerLeft (tilde.functor A)
      (Functor.isoWhiskerRight (Scheme.Modules.pullbackId (Spec A)).symm moduleSpecΓFunctor ≪≫
        Functor.isoWhiskerLeft (Scheme.Modules.pullback (𝟙 (Spec A)))
          (moduleSpecΓFunctorIso A)) ≪≫
    Functor.isoWhiskerRight (J.testIso (Scheme.Etale.mk (𝟙 (Spec A)))).symm
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom)

/-- A morphism from the sheaf associated with `A` is determined by its value on global sections. -/
theorem hom_ext_of_globalSections {N : EtaleModules O (Spec A)}
    {f g : J.functor.obj (ModuleCat.of A A) ⟶ N}
    (h : (etaleGlobalSections O A).map f = (etaleGlobalSections O A).map g) : f = g := by
  let R := etaleStructureRing O (Spec A)
  let e := AffineEtaleModuleUnit.unitIso J
  let U := op (Scheme.Etale.mk (𝟙 (Spec A)))
  rw [← cancel_epi e.inv]
  apply (SheafOfModules.unitHomEquiv N).injective
  refine SheafOfModules.sections_ext_of_isTerminal
    (MorphismProperty.Over.mkIdTerminal @Etale (Spec A)) N ?_
  exact congrArg (fun ψ : (etaleGlobalSections O A).obj _ ⟶ (etaleGlobalSections O A).obj N ↦
    ψ (e.inv.val.app U (1 : R.obj.obj U))) h

/-- **The functor `J` is bijective on morphisms with source `A`.** -/
theorem bijective_map (M : ModuleCat.{u} A) :
    Function.Bijective (J.functor.map : (ModuleCat.of A A ⟶ M) → _) := by
  have h₁ : (J.functor ⋙ etaleGlobalSections O A).Full := Functor.Full.of_iso J.sectionsIso
  have h₂ : (J.functor ⋙ etaleGlobalSections O A).Faithful := Functor.Faithful.of_iso J.sectionsIso
  constructor
  · intro f g h
    exact (J.functor ⋙ etaleGlobalSections O A).map_injective
      (congrArg (etaleGlobalSections O A).map h)
  · intro f
    obtain ⟨g, hg⟩ := (J.functor ⋙ etaleGlobalSections O A).map_surjective
      ((etaleGlobalSections O A).map f)
    exact ⟨g, J.hom_ext_of_globalSections hg⟩

end AffineEtaleModuleSource

end MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
