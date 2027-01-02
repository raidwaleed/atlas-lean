/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit

/-!
# Pointwise left Kan extensions with essentially small comma categories

The original source and target categories may have independent object and
morphism universes. Only the costructured-arrow categories used for the
pointwise colimits are required to be essentially small in the unchanged
coefficient universe.

For a representably flat functor, native small-model equivalences identify each
such colimit with a filtered small colimit. This proves finite-limit preservation
for the actual chosen left Kan extension in concrete coefficient categories
whose forgetful functor preserves finite limits and filtered colimits and
reflects isomorphisms. In particular, the native structural hypotheses apply to
abelian groups in the coefficient universe.

The pointwise argument extends the small-category construction of Andrew Yang
in Mathlib's `CategoryTheory.Functor.Flat` (2021). The colimit comparison and its
unit are the native general-universe pointwise Kan-extension constructions.
No finite completeness of the original target category is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory.Limits Opposite

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Functor

attribute [local implicit_reducible] CategoryTheory.Functor.lan CategoryTheory.Functor.leftKanExtension
  CategoryTheory.Limits.colimit.cocone

section Evaluation

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (L : C ⥤ D) (E : Type u₃) [Category.{v₃} E]
variable [∀ X : D, HasColimitsOfShape (CostructuredArrow L X) E]

/-- Evaluation of the actual pointwise left Kan extension is its native comma colimit,
without equating the source, target or coefficient universes. -/
def lanEvaluationIsoColimGeneral (X : D) :
    L.lan ⋙ (evaluation D E).obj X ≅
      (whiskeringLeft _ _ E).obj (CostructuredArrow.proj L X) ⋙ colim :=
  NatIso.ofComponents (fun P => L.leftKanExtensionObjIsoColimit P X) fun {P Q} φ => by
    apply (L.isPointwiseLeftKanExtensionLeftKanExtensionUnit P X).hom_ext
    intro T
    have hunit : φ.app T.left ≫ (L.leftKanExtensionUnit Q).app T.left =
        (L.leftKanExtensionUnit P).app T.left ≫ (L.lan.map φ).app (L.obj T.left) :=
      congr_app (L.lanUnit.naturality φ) T.left
    have hQ : (L.leftKanExtensionUnit Q).app T.left ≫ (L.lan.obj Q).map T.hom ≫
        (L.leftKanExtensionObjIsoColimit Q X).hom = colimit.ι (CostructuredArrow.proj L X ⋙ Q) T :=
      L.ι_leftKanExtensionObjIsoColimit_hom Q X T
    change ((L.leftKanExtensionUnit P).app T.left ≫ (L.leftKanExtension P).map T.hom) ≫
        ((L.lan.map φ).app X ≫ (L.leftKanExtensionObjIsoColimit Q X).hom) =
      ((L.leftKanExtensionUnit P).app T.left ≫ (L.leftKanExtension P).map T.hom) ≫
        ((L.leftKanExtensionObjIsoColimit P X).hom ≫
          colim.map (Functor.whiskerLeft (CostructuredArrow.proj L X) φ))
    simp only [Category.assoc]
    rw [NatTrans.naturality_assoc, ← reassoc_of% hunit, hQ,
      reassoc_of% (L.ι_leftKanExtensionObjIsoColimit_hom P X T)]
    simp only [colim_map, ι_colimMap, Functor.whiskerLeft_app]
    rfl

end Evaluation

section ColimitExistence

variable (E : Type u₃) [Category.{w} E] [HasColimitsOfSize.{w, w} E]
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (L : C ⥤ D)
variable [∀ X : D, EssentiallySmall.{w} (CostructuredArrow L X)]

private theorem costructuredArrow_hasColimits (X : D) :
    HasColimitsOfShape (CostructuredArrow L X) E :=
  hasColimitsOfShape_of_essentiallySmall _ _

private theorem costructuredArrow_hasPointwiseLeftKanExtension (P : C ⥤ E) :
    L.HasPointwiseLeftKanExtension P := by
  intro X
  let : HasColimitsOfShape (CostructuredArrow L X) E := costructuredArrow_hasColimits E L X
  infer_instance

private theorem costructuredArrow_hasLeftKanExtension (P : C ⥤ E) : L.HasLeftKanExtension P := by
  let : L.HasPointwiseLeftKanExtension P := costructuredArrow_hasPointwiseLeftKanExtension E L P
  exact HasLeftKanExtension.mk _ (pointwiseLeftKanExtensionUnit L P)

/-- Essentially small comma categories and actual small coefficient colimits give
the native left Kan extension for every original functor. -/
theorem hasLeftKanExtensions_of_essentiallySmall : ∀ P : C ⥤ E, L.HasLeftKanExtension P :=
  fun P => costructuredArrow_hasLeftKanExtension E L P

end ColimitExistence

attribute [local instance] costructuredArrow_hasColimits costructuredArrow_hasPointwiseLeftKanExtension
  costructuredArrow_hasLeftKanExtension hasLeftKanExtensions_of_essentiallySmall

section ConcreteCoefficients

variable (E : Type u₃) [Category.{w} E]
variable {FE : E → E → Type*} {CE : E → Type w}
variable [∀ X Y, FunLike (FE X Y) (CE X) (CE Y)] [ConcreteCategory.{w} E FE]
variable [HasFiniteLimits E] [HasColimitsOfSize.{w, w} E]
variable [PreservesFiniteLimits (forget E)] [(forget E).ReflectsIsomorphisms]
variable [PreservesFilteredColimitsOfSize.{w, w} (forget E)]

include FE CE

private theorem colim_preservesFiniteLimits_of_essentiallySmall
    (I : Type u₄) [Category.{v₄} I] [EssentiallySmall.{w} I] [IsFiltered I]
    [HasColimitsOfShape I E] : PreservesFiniteLimits (colim : (I ⥤ E) ⥤ E) := by
  let e := equivSmallModel.{w} I
  let : IsFiltered (SmallModel.{w} I) := IsFiltered.of_equivalence e
  let : Small.{w} (SmallModel.{w} I) := inferInstance
  let : HasColimitsOfShape (SmallModel.{w} I) E := inferInstance
  let : PreservesColimitsOfShape (SmallModel.{w} I) (forget E) := inferInstance
  let : PreservesFiniteLimits (colim : (SmallModel.{w} I ⥤ E) ⥤ E) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{w}
    intro J _ _
    let : ReflectsLimitsOfShape J (forget E) := reflectsLimitsOfShape_of_reflectsIsomorphisms
    exact filtered_colim_preservesFiniteLimits
  let : PreservesFiniteLimits ((whiskeringLeft _ _ E).obj e.inverse) := inferInstance
  let : PreservesFiniteLimits
      ((whiskeringLeft _ _ E).obj e.inverse ⋙ (colim : (SmallModel.{w} I ⥤ E) ⥤ E)) :=
    comp_preservesFiniteLimits _ _
  let h : ((whiskeringLeft _ _ E).obj e.inverse ⋙ (colim : (SmallModel.{w} I ⥤ E) ⥤ E)) ≅
      (colim : (I ⥤ E) ⥤ E) := Functor.Final.colimIso (E := E) e.inverse
  exact preservesFiniteLimits_of_natIso h

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (G : C ⥤ D) [RepresentablyFlat G]
variable [∀ X : Dᵒᵖ, EssentiallySmall.{w} (CostructuredArrow G.op X)]

/-- The actual left Kan extension along the opposite of a flat functor preserves
finite limits when its comma categories are essentially small in the coefficient
universe. The original categories themselves need not be small. -/
theorem lan_preservesFiniteLimits_of_essentiallySmall :
    PreservesFiniteLimits (G.op.lan : (Cᵒᵖ ⥤ E) ⥤ Dᵒᵖ ⥤ E) := by
  let : ∀ P : Cᵒᵖ ⥤ E, G.op.HasLeftKanExtension P := hasLeftKanExtensions_of_essentiallySmall E G.op
  let : ∀ X : Dᵒᵖ, HasColimitsOfShape (CostructuredArrow G.op X) E :=
    fun X => costructuredArrow_hasColimits E G.op X
  apply preservesFiniteLimits_of_evaluation
  intro X
  let : IsFiltered (CostructuredArrow G.op X) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence G (unop X))
  let : PreservesFiniteLimits (colim : (CostructuredArrow G.op X ⥤ E) ⥤ E) :=
    colim_preservesFiniteLimits_of_essentiallySmall E (CostructuredArrow G.op X)
  let : PreservesFiniteLimits
      ((whiskeringLeft _ _ E).obj (CostructuredArrow.proj G.op X) ⋙ colim) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (lanEvaluationIsoColimGeneral G.op E X).symm

end ConcreteCoefficients

end CategoryTheory.Functor
