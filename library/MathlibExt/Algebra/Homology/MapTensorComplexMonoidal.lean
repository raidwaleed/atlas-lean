/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MapTensorComplexUnitality
public import MathlibExt.Algebra.Homology.MapTensorComplexAssociativity
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

/-!
# The actual monoidal coefficient functor on integer complexes

The constructed tensorator, unit map and their proved coherence equations
give the lax-monoidal structure on the existing functor on complexes.
Their actual isomorphisms give the monoidal structure by the native
`Monoidal.ofLaxMonoidal` constructor. Nothing about the lifted functor is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

universe uC vC uD vD

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]
  [IsIso (Functor.LaxMonoidal.ε F)]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) C]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) D]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) F]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ W X Y Z : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ W X Y Z : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt W X Y Z]

/-- The lax-monoidal structure is the constructed tensorator and unit,
with each axiom proved by the actual complex coherence equations. -/
def mapHomologicalComplexLaxMonoidal :
    (F.mapHomologicalComplex (.up ℤ)).LaxMonoidal where
  ε := (mapTensorUnitIso F).hom
  μ := fun K L => mapTensorComparison F K L
  μ_natural_left := by
    intro K L f M
    let Q : CochainComplex C ℤ ⥤ CochainComplex D ℤ := F.mapHomologicalComplex (.up ℤ)
    have hid : Q.map (𝟙 M) = 𝟙 (Q.obj M) := Q.map_id M
    have hNat : tensorHom (Q.map f) (Q.map (𝟙 M)) ≫ mapTensorComparison F L M =
        mapTensorComparison F K M ≫ Q.map (tensorHom f (𝟙 M)) :=
      mapTensorComparison_naturality F f (𝟙 M)
    change tensorHom (Q.map f) (𝟙 (Q.obj M)) ≫ mapTensorComparison F L M =
      mapTensorComparison F K M ≫ Q.map (tensorHom f (𝟙 M))
    exact (congrArg (fun g : Q.obj M ⟶ Q.obj M =>
      tensorHom (Q.map f) g ≫ mapTensorComparison F L M) hid).symm.trans hNat
  μ_natural_right := by
    intro K L M f
    let Q : CochainComplex C ℤ ⥤ CochainComplex D ℤ := F.mapHomologicalComplex (.up ℤ)
    have hid : Q.map (𝟙 M) = 𝟙 (Q.obj M) := Q.map_id M
    have hNat : tensorHom (Q.map (𝟙 M)) (Q.map f) ≫ mapTensorComparison F M L =
        mapTensorComparison F M K ≫ Q.map (tensorHom (𝟙 M) f) :=
      mapTensorComparison_naturality F (𝟙 M) f
    change tensorHom (𝟙 (Q.obj M)) (Q.map f) ≫ mapTensorComparison F M L =
      mapTensorComparison F M K ≫ Q.map (tensorHom (𝟙 M) f)
    exact (congrArg (fun g : Q.obj M ⟶ Q.obj M =>
      tensorHom g (Q.map f) ≫ mapTensorComparison F M L) hid).symm.trans hNat
  associativity := mapTensorComparison_associativity F
  left_unitality := fun K => (mapTensorComparison_left_unitality F K).symm
  right_unitality := fun K => (mapTensorComparison_right_unitality F K).symm

variable [∀ X Y : C, IsIso (Functor.LaxMonoidal.μ F X Y)]

/-- The lifted monoidal structure is earned from the actual tensorator/unit
isomorphisms and the proved lax-monoidal structure. -/
def mapHomologicalComplexMonoidal :
    (F.mapHomologicalComplex (.up ℤ)).Monoidal := by
  let Q := F.mapHomologicalComplex (.up ℤ)
  let lax : Q.LaxMonoidal := mapHomologicalComplexLaxMonoidal F
  have hUnit : @Functor.LaxMonoidal.ε _ _ _ _ _ _ Q lax = (mapTensorUnitIso F).hom := rfl
  have hTensor (K L : CochainComplex C ℤ) :
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ Q lax K L = mapTensorComparison F K L := rfl
  have unitIso : IsIso (@Functor.LaxMonoidal.ε _ _ _ _ _ _ Q lax) := by
    rw [hUnit]
    exact (mapTensorUnitIso F).isIso_hom
  have tensorIso (K L : CochainComplex C ℤ) :
      IsIso (@Functor.LaxMonoidal.μ _ _ _ _ _ _ Q lax K L) := by
    rw [hTensor K L]
    exact mapTensorComparison_isIso F K L
  exact @Functor.Monoidal.ofLaxMonoidal _ _ _ _ _ _ Q lax unitIso tensorIso

/-- The earned lifted unit is the original constructed complex-unit map. -/
theorem mapHomologicalComplexMonoidal_ε :
    letI := mapHomologicalComplexMonoidal F
    Functor.LaxMonoidal.ε (F.mapHomologicalComplex (.up ℤ)) = (mapTensorUnitIso F).hom :=
  rfl

/-- The earned lifted tensorator is the original totalized coefficient tensorator. -/
theorem mapHomologicalComplexMonoidal_μ (K L : CochainComplex C ℤ) :
    letI := mapHomologicalComplexMonoidal F
    Functor.LaxMonoidal.μ (F.mapHomologicalComplex (.up ℤ)) K L =
      mapTensorComparison F K L := rfl

end HomologicalComplex

namespace CochainComplex.Convolution

section ScalarExtension

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

local instance extendScalarsLift_additive (σ : R →+* S) :
    (ModuleCat.extendScalars.{u, u, u} σ).Additive := by
  exact (CategoryTheory.preservesFiniteColimits_le_additiveFunctor _ _) _ (by
    rw [ObjectProperty.preservesFiniteColimits_iff]
    infer_instance)

local instance extendScalarsLift_tensorator_isIso (σ : R →+* S) :
    ∀ X Y : ModuleCat.{u} R,
      IsIso (Functor.LaxMonoidal.μ (ModuleCat.extendScalars.{u, u, u} σ) X Y) :=
  fun X Y => by infer_instance

/-- The actual lifted scalar-extension structure is constructed from the proved
unit/tensor coherence and native scalar-extension data, not supplied as an input. -/
def extendScalarsMapHomologicalComplexMonoidal (σ : R →+* S) :
    ((ModuleCat.extendScalars.{u, u, u} σ).mapHomologicalComplex (.up ℤ)).Monoidal :=
  HomologicalComplex.mapHomologicalComplexMonoidal (ModuleCat.extendScalars.{u, u, u} σ)

end ScalarExtension

end CochainComplex.Convolution
