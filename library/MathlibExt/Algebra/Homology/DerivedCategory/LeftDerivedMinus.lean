/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The definitions `DerivedCategory.Minus.Q`, `DerivedCategory.Minus.QCompιIso`, and the
additive instance are adapted from Mathlib/Algebra/Homology/DerivedCategory/Plus.lean.

Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.MinusOppositeEquivalence
public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinusDual

/-!
# Left derived functors on bounded-above derived categories

Let `C,D` be abelian, with independently chosen derived categories for the two categories. The
category `CochainComplex.Minus C` localizes at its
quasi-isomorphisms to `DerivedCategory.Minus C` through `DerivedCategory.Minus.Q`.

For additive `F : C ⥤ D` and enough projectives in `C`, opposite right derivation gives
`F.leftDerivedFunctorMinus : DerivedCategory.Minus C ⥤ DerivedCategory.Minus D`.
Opposite derived categories are used in the Prop-valued localization, existence, and
projective-computation proofs.
Its counit is `Q C ⋙ F.leftDerivedFunctorMinus ⟶ F.mapCochainComplexMinus ⋙ Q D`.
For a bounded-above complex with projective terms, the counit computes the derived
value by the termwise mapped complex, with no exactness assumption on `F`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC uD vD wC wCo wD wDo

namespace DerivedCategory.Minus

variable (C : Type uC) [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

/-- For abelian `C` with a chosen derived category, localization of bounded-above
cochain complexes into `DerivedCategory.Minus C`. -/
@[implicit_reducible]
def Q : CochainComplex.Minus C ⥤ DerivedCategory.Minus C :=
  ObjectProperty.lift _ (CochainComplex.Minus.ι C ⋙ DerivedCategory.Q)
    (fun ⟨K, n, hn⟩ => ⟨n, by dsimp; infer_instance⟩)

/-- For abelian `C` with a chosen derived category, bounded-above localization agrees
with localization of the underlying cochain complex. -/
def QCompιIso : Q C ⋙ DerivedCategory.Minus.ι ≅
    CochainComplex.Minus.ι C ⋙ DerivedCategory.Q :=
  ObjectProperty.liftCompιIso ..

instance : (Q C).Additive :=
  have := Functor.additive_of_iso (QCompιIso C).symm
  Functor.additive_of_comp_faithful _ DerivedCategory.Minus.ι

variable [HasDerivedCategory.{wCo} Cᵒᵖ]

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, bounded-above localization
commutes with the opposite bounded-below equivalences. -/
def QCompMinusOppositeEquivalenceIso :
    Q C ⋙ (DerivedCategory.minusOppositeEquivalence C).functor ≅
      (CochainComplex.minusOppositePlusEquivalence C).functor ⋙ BoundedAboveDual.Q C := by
  let R := CategoryTheory.opOp (DerivedCategory C) ⋙ (DerivedCategory.Opposite.forward C).op
  let e :
      (Q C ⋙ (DerivedCategory.minusOppositeEquivalence C).functor) ⋙
          (DerivedCategory.Plus.ι (C := Cᵒᵖ)).op ≅
        ((CochainComplex.minusOppositePlusEquivalence C).functor ⋙ BoundedAboveDual.Q C) ⋙
          (DerivedCategory.Plus.ι (C := Cᵒᵖ)).op :=
    Functor.isoWhiskerRight (QCompιIso C) R ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (CochainComplex.Minus.ι C)
        (DerivedCategory.Opposite.QCompReflectionIso C) ≪≫
      (Functor.associator _ _ _).symm
  exact (((DerivedCategory.TStructure.t (C := Cᵒᵖ)).plus.fullyFaithfulι).op.whiskeringRight
    (CochainComplex.Minus C)).preimageIso e

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, bounded-above localization is
isomorphic to the opposite equivalence of complexes, followed by opposite bounded-below
localization and the inverse opposite equivalence of derived categories. -/
private def oppositeComparisonIso :
    ((CochainComplex.minusOppositePlusEquivalence C).functor ⋙ BoundedAboveDual.Q C) ⋙
        (DerivedCategory.minusOppositeEquivalence C).inverse ≅ Q C :=
  Functor.isoWhiskerRight (QCompMinusOppositeEquivalenceIso C).symm
      (DerivedCategory.minusOppositeEquivalence C).inverse ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Q C) (DerivedCategory.minusOppositeEquivalence C).unitIso.symm ≪≫
    Functor.rightUnitor _

omit [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wCo} Cᵒᵖ] in
/-- For abelian `C`, the equivalence from bounded-above complexes in `C` to the opposite of
bounded-below complexes in `Cᵒᵖ`, as a morphism of localizers for the quasi-isomorphisms. -/
private def oppositeLocalizer : LocalizerMorphism (CochainComplex.Minus.quasiIso C)
    (CochainComplex.Plus.quasiIso Cᵒᵖ).op where
  functor := (CochainComplex.minusOppositePlusEquivalence C).functor
  map _ _ f hf := (CochainComplex.minusOppositePlusEquivalence_map_quasiIso_iff C f).2 hf

omit [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wCo} Cᵒᵖ] in
/-- For abelian `C`, the functor of `oppositeLocalizer C` is an equivalence. -/
private instance oppositeLocalizer_isEquivalence : (oppositeLocalizer C).functor.IsEquivalence :=
  (CochainComplex.minusOppositePlusEquivalence C).isEquivalence_functor

omit [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wCo} Cᵒᵖ] in
/-- For abelian `C`, `oppositeLocalizer C` induces an equivalence between the localizations of
bounded-above complexes in `C` and of the opposite of bounded-below complexes in `Cᵒᵖ` at the
quasi-isomorphisms. -/
private instance oppositeLocalizer_isLocalizedEquivalence :
    (oppositeLocalizer C).IsLocalizedEquivalence :=
  .of_equivalence _ fun _ _ f hf =>
    ⟨_, _, _, CochainComplex.quasiIso_minusOppositePlusEquivalence_inverse_map C f hf,
      ⟨((Functor.mapArrowFunctor _ _).mapIso
        (CochainComplex.minusOppositePlusEquivalence C).counitIso).app (Arrow.mk f)⟩⟩

omit [HasDerivedCategory.{wCo} Cᵒᵖ] in
instance localization : (Q C).IsLocalization (CochainComplex.Minus.quasiIso C) := by
  let _ := HasDerivedCategory.standard Cᵒᵖ
  exact Functor.IsLocalization.of_equivalence_target
    ((oppositeLocalizer C).functor ⋙ BoundedAboveDual.Q C) (CochainComplex.Minus.quasiIso C) _
    (DerivedCategory.minusOppositeEquivalence C).symm (oppositeComparisonIso C)

end DerivedCategory.Minus

namespace DerivedCategory.LeftDerivedMinus

section Underived

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- For `F : C ⥤ D` preserving zero morphisms, from a category with zero morphisms to an
abelian category with a chosen derived category of `D`, termwise application to bounded-above
complexes followed by localization. Additive `F` between abelian categories is a special case. -/
def underived : CochainComplex.Minus C ⥤ DerivedCategory.Minus D :=
  F.mapCochainComplexMinus ⋙ DerivedCategory.Minus.Q D

end Underived

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wCo} Cᵒᵖ]
  [HasDerivedCategory.{wD} D] [HasDerivedCategory.{wDo} Dᵒᵖ]
  (F : C ⥤ D) [F.Additive]

variable [EnoughProjectives C]

private def postDerived : (DerivedCategory.Plus Cᵒᵖ)ᵒᵖ ⥤ DerivedCategory.Minus D :=
  BoundedAboveDual.leftDerived F ⋙ (DerivedCategory.minusOppositeEquivalence D).inverse

private def postUnderived : (CochainComplex.Plus Cᵒᵖ)ᵒᵖ ⥤ DerivedCategory.Minus D :=
  (BoundedAboveDual.mapComplex F ⋙ BoundedAboveDual.Q D) ⋙
    (DerivedCategory.minusOppositeEquivalence D).inverse

private def postCounit : BoundedAboveDual.Q C ⋙ postDerived F ⟶ postUnderived F :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (BoundedAboveDual.counit F)
      (DerivedCategory.minusOppositeEquivalence D).inverse

private def underivedComparisonIso :
    (CochainComplex.minusOppositePlusEquivalence C).functor ⋙ postUnderived F ≅ underived F :=
  Functor.isoWhiskerLeft F.mapCochainComplexMinus
    (DerivedCategory.Minus.oppositeComparisonIso D)

end DerivedCategory.LeftDerivedMinus

namespace CategoryTheory.Functor

open DerivedCategory.LeftDerivedMinus

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  [EnoughProjectives C] (F : C ⥤ D) [F.Additive]

section DualConstruction

variable [HasDerivedCategory.{wCo} Cᵒᵖ] [HasDerivedCategory.{wDo} Dᵒᵖ]

private def dualTransport : DerivedCategory.Minus C ⥤ DerivedCategory.Minus D :=
  (DerivedCategory.minusOppositeEquivalence C).functor ⋙ postDerived F

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of both categories and their opposites, the counit
`Q C ⋙ LF ⟶ F.mapCochainComplexMinus ⋙ Q D` of bounded-above left derivation. -/
private def dualTransportCounit :
    DerivedCategory.Minus.Q C ⋙ dualTransport F ⟶ underived F :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (DerivedCategory.Minus.QCompMinusOppositeEquivalenceIso C).hom
      (postDerived F) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (CochainComplex.minusOppositePlusEquivalence C).functor (postCounit F) ≫
    (underivedComparisonIso F).hom

private theorem dualTransport_isLeftDerived :
    (dualTransport F).IsLeftDerivedFunctor (dualTransportCounit F)
      (CochainComplex.Minus.quasiIso C) := by
  let _ : (DerivedCategory.minusOppositeEquivalence D).inverse.IsRightAdjoint :=
    (DerivedCategory.minusOppositeEquivalence D).isRightAdjoint_inverse
  have hPost : (postDerived F).IsLeftDerivedFunctor (postCounit F)
      (CochainComplex.Plus.quasiIso Cᵒᵖ).op := by
    dsimp only [postDerived, postCounit, postUnderived]
    infer_instance
  exact (LocalizerMorphism.isLeftDerivedFunctor_iff_precomp
    (DerivedCategory.Minus.oppositeLocalizer C)
    (DerivedCategory.Minus.Q C) (DerivedCategory.BoundedAboveDual.Q C)
    (DerivedCategory.minusOppositeEquivalence C).functor
    (DerivedCategory.Minus.QCompMinusOppositeEquivalenceIso C).symm
    (dualTransportCounit F) (postCounit F)
    (underivedComparisonIso F) (Iso.refl _) (Category.id_comp (dualTransportCounit F)).symm).1 hPost

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of both categories and their opposites, the counit
is invertible on a bounded-above complex `K` whose every term is projective. -/
private theorem dualTransportCounit_isIso_of_projective (K : CochainComplex.Minus C)
    [∀ n : ℤ, Projective (K.obj.X n)] :
    IsIso ((dualTransportCounit F).app K) := by
  have := DerivedCategory.BoundedAboveDual.counit_isIso_of_projective F K
  have : IsIso ((underivedComparisonIso F).hom.app K) := NatIso.hom_app_isIso _ _
  dsimp only [dualTransport, dualTransportCounit, postCounit, postDerived, postUnderived,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  repeat' first | assumption | infer_instance | refine IsIso.comp_isIso' ?_ ?_

end DualConstruction

omit [HasDerivedCategory.{wC} C] in
/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and a chosen derived category of `D`, bounded-above termwise localization has a left
derived functor. -/
instance hasLeftDerivedFunctorMinus :
    (underived F).HasLeftDerivedFunctor (CochainComplex.Minus.quasiIso C) := by
  let _ := HasDerivedCategory.standard C
  let _ := HasDerivedCategory.standard Cᵒᵖ
  let _ := HasDerivedCategory.standard Dᵒᵖ
  let _ : (dualTransport F).IsLeftDerivedFunctor (dualTransportCounit F)
      (CochainComplex.Minus.quasiIso C) := dualTransport_isLeftDerived F
  exact Functor.HasLeftDerivedFunctor.mk' (dualTransport F) (dualTransportCounit F)

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of `C,D`, the left derived functor `D⁻(C) ⥤ D⁻(D)`
of termwise bounded-above localization. -/
@[no_expose]
def leftDerivedFunctorMinus : DerivedCategory.Minus C ⥤ DerivedCategory.Minus D :=
  (underived F).totalLeftDerived (DerivedCategory.Minus.Q C) (CochainComplex.Minus.quasiIso C)

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of `C,D`, the counit
`Q C ⋙ LF ⟶ F.mapCochainComplexMinus ⋙ Q D` of bounded-above left derivation. -/
@[no_expose]
def leftDerivedFunctorMinusCounit :
    DerivedCategory.Minus.Q C ⋙ F.leftDerivedFunctorMinus ⟶ underived F :=
  (underived F).totalLeftDerivedCounit (DerivedCategory.Minus.Q C)
    (CochainComplex.Minus.quasiIso C)

instance leftDerivedFunctorMinus_isLeftDerived :
    F.leftDerivedFunctorMinus.IsLeftDerivedFunctor F.leftDerivedFunctorMinusCounit
      (CochainComplex.Minus.quasiIso C) := by
  dsimp only [leftDerivedFunctorMinus, leftDerivedFunctorMinusCounit]
  infer_instance

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of `C,D`, the counit is invertible on every bounded-above
complex `K` whose terms are projective. -/
theorem leftDerivedFunctorMinusCounit_isIso_of_projective (K : CochainComplex.Minus C)
    [∀ n : ℤ, Projective (K.obj.X n)] :
    IsIso (F.leftDerivedFunctorMinusCounit.app K) := by
  let _ := HasDerivedCategory.standard Cᵒᵖ
  let _ := HasDerivedCategory.standard Dᵒᵖ
  have := dualTransport_isLeftDerived F
  have := dualTransportCounit_isIso_of_projective F K
  let e := Functor.leftDerivedUnique (LF := F.leftDerivedFunctorMinus) (LF' := dualTransport F)
    (α := F.leftDerivedFunctorMinusCounit) (α'₂ := dualTransportCounit F)
    (W := CochainComplex.Minus.quasiIso C)
  have h : e.hom.app _ ≫ (dualTransportCounit F).app K = F.leftDerivedFunctorMinusCounit.app K := by
    simp [e]
  rw [← h]
  infer_instance

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of `C,D`, a bounded-above complex `K` of projective terms
has the computation isomorphism `LF(Q_C K) ≅ Q_D(FK)`. -/
def leftDerivedFunctorMinusObjIso (K : CochainComplex.Minus C)
    [∀ n : ℤ, Projective (K.obj.X n)] :
    F.leftDerivedFunctorMinus.obj ((DerivedCategory.Minus.Q C).obj K) ≅
      (DerivedCategory.Minus.Q D).obj (F.mapCochainComplexMinus.obj K) := by
  exact @CategoryTheory.asIso _ _ _ _ (F.leftDerivedFunctorMinusCounit.app K)
    (F.leftDerivedFunctorMinusCounit_isIso_of_projective K)

end CategoryTheory.Functor

end
