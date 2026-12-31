/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorHomology
public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerived
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDirectImage

/-!
# Higher direct images and relative small étale hypercohomology

For a morphism of schemes, derive the literal direct image and its underlying
presheaf on the small étale sites. Exact sheafification recovers the derived
direct image. Taking cohomology gives the natural sheafification comparison
for its higher direct images. On a K-injective model, sections and restrictions
of the relative hypercohomology presheaf come from the literal base-change
objects and maps.

See the Stacks Project, Tags [0D6H](https://stacks.math.columbia.edu/tag/0D6H),
[0D6I](https://stacks.math.columbia.edu/tag/0D6I) and
[0BKV](https://stacks.math.columbia.edu/tag/0BKV).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels (etaleBaseChange)

universe u w wX wY wP

namespace AlgebraicGeometry.Scheme.DerivedSections

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [UnivLE.{u, w}]

attribute [local instance] smallEtaleDirectImage_additive

/-- The presheaf underlying direct image, given by restriction along small étale base change. -/
abbrev smallEtaleDirectImagePresheaf :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{w} ⥤ Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w} :=
  smallEtaleDirectImage.{u, w} f ⋙ sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{w}

section Derived

variable
  [HasDerivedCategory.{wX} (Sheaf X.smallEtaleTopology AddCommGrpCat.{w})]
  [HasDerivedCategory.{wY} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{w})]
  [HasDerivedCategory.{wP} (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w})]

/-- The unbounded right derived small étale direct image. -/
def smallEtaleRightDerivedDirectImage :
    DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ⥤
      DerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{w}) :=
  ((smallEtaleDirectImage.{u, w} f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) (ComplexShape.up ℤ))

/-- Unbounded direct image with values in the derived category of small étale presheaves. -/
def smallEtaleRightDerivedDirectImagePresheaf :
    DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ⥤
      DerivedCategory (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w}) :=
  (Functor.mapHomotopyCategory
      (smallEtaleDirectImagePresheaf f :
        Sheaf X.smallEtaleTopology AddCommGrpCat.{w} ⥤ Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w})
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) (ComplexShape.up ℤ))

/-- Exact sheafification of derived presheaf direct image is derived sheaf direct image.
The comparison is induced by the ordinary sheafification counit and the canonical units. -/
def smallEtaleRightDerivedDirectImageSheafificationIso :
    (smallEtaleRightDerivedDirectImage f :
      DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ⥤
        DerivedCategory (Sheaf Y.smallEtaleTopology AddCommGrpCat.{w})) ≅
      smallEtaleRightDerivedDirectImagePresheaf f ⋙
        (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{w}).mapDerivedCategory := by
  let shape := ComplexShape.up ℤ
  let qX := DerivedCategory.Qh (C := Sheaf X.smallEtaleTopology AddCommGrpCat.{w})
  let qY := DerivedCategory.Qh (C := Sheaf Y.smallEtaleTopology AddCommGrpCat.{w})
  let qP := DerivedCategory.Qh (C := Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w})
  let W := HomotopyCategory.quasiIso (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) shape
  let F := smallEtaleDirectImage.{u, w} f
  let inclusion := sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{w}
  let S := presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{w}
  let P := F ⋙ inclusion
  let ordinaryIso : P ⋙ S ≅ F :=
    Functor.associator F inclusion S ≪≫
      Functor.isoWhiskerLeft F (asIso (sheafificationAdjunction
        Y.smallEtaleTopology AddCommGrpCat.{w}).counit) ≪≫ Functor.rightUnitor F
  let homotopyIso := Functor.mapHomotopyCategoryCompIso ordinaryIso shape
  let αP := (P.mapHomotopyCategory shape ⋙ qP).totalRightDerivedUnit qX W
  let αS := S.mapDerivedCategoryFactorsh.inv
  let αF := (F.mapHomotopyCategory shape ⋙ qY).totalRightDerivedUnit qX W
  let δ := Functor.natTransOfIsRightDerivedFunctorComp homotopyIso qX qP qY W αP αS αF
  let : IsIso δ := by
    refine (NatTrans.isIso_iff_isIso_app δ).2 fun K => ?_
    let q := DerivedCategory.Q (C := Sheaf X.smallEtaleTopology AddCommGrpCat.{w})
    obtain ⟨I, a, hI, ha⟩ :=
      CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) (q.objPreimage K)
    let : I.IsKInjective := hI
    let Iq := (HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) shape).obj I
    let : IsIso (q.map a) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) a).2 ha
    let e : qX.obj Iq ≅ K :=
      (DerivedCategory.quotientCompQhIso (Sheaf X.smallEtaleTopology AddCommGrpCat.{w})).app I ≪≫
        (asIso (q.map a)).symm ≪≫ q.objObjPreimageIso K
    have hF : IsIso (αF.app Iq) :=
      Functor.isIso_rightDerivedUnit_app_of_isKInjective (F.mapHomotopyCategory shape ⋙ qY)
        qX _ αF I
    have hP : IsIso (αP.app Iq) :=
      Functor.isIso_rightDerivedUnit_app_of_isKInjective (P.mapHomotopyCategory shape ⋙ qP)
        qX _ αP I
    have hS : IsIso (αS.app ((P.mapHomotopyCategory shape).obj Iq)) := by
      dsimp only [αS]
      infer_instance
    exact (NatTrans.isIso_app_iff_of_iso δ e).1
      (Functor.isIso_natTransOfIsRightDerivedFunctorComp_app
        homotopyIso qX qP qY W αP αS αF Iq hF hP hS)
  unfold smallEtaleRightDerivedDirectImage smallEtaleRightDerivedDirectImagePresheaf
  exact asIso δ

/-- Relative small étale hypercohomology as a presheaf on the target's small étale site. -/
def smallEtaleRelativeHypercohomology (degree : ℤ) :
    DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ⥤ Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w} :=
  smallEtaleRightDerivedDirectImagePresheaf f ⋙
    DerivedCategory.homologyFunctor (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w}) degree

/-- The cohomology sheaf of unbounded small étale direct image is the sheafification of
the relative hypercohomology presheaf. -/
def smallEtaleHigherDirectImageSheafificationIso (degree : ℤ) :
    (smallEtaleRightDerivedDirectImage f ⋙
      DerivedCategory.homologyFunctor (Sheaf Y.smallEtaleTopology AddCommGrpCat.{w}) degree) ≅
      smallEtaleRelativeHypercohomology f degree ⋙ presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{w} :=
  Functor.isoWhiskerRight (smallEtaleRightDerivedDirectImageSheafificationIso f)
      (DerivedCategory.homologyFunctor (Sheaf Y.smallEtaleTopology AddCommGrpCat.{w}) degree) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (Functor.mapDerivedCategoryHomologyIso (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{w}) degree) ≪≫
    (Functor.associator _ _ _).symm

end Derived

/-- The presheaf complex obtained from the literal direct image of a cochain complex. -/
abbrev smallEtaleDirectImagePresheafComplex (I : CochainComplex
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ℤ) :
    CochainComplex (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w}) ℤ :=
  ((smallEtaleDirectImagePresheaf f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I

/-- Evaluating the direct-image presheaf complex computes sections over the actual base-change object. -/
abbrev smallEtaleRelativeSectionsComplex (I : CochainComplex
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ℤ) (V : Y.Etale) :
    CochainComplex AddCommGrpCat.{w} ℤ :=
  (((CategoryTheory.evaluation Y.Etaleᵒᵖ AddCommGrpCat.{w}).obj (op V)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (smallEtaleDirectImagePresheafComplex f I)

/-- The degreewise sections are at the literal fiber product over the source scheme. -/
theorem smallEtaleRelativeSectionsComplex_X (I : CochainComplex
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ℤ) (V : Y.Etale) (i : ℤ) :
    (smallEtaleRelativeSectionsComplex f I V).X i =
      (I.X i).obj.obj (op (Scheme.Etale.mk (pullback.snd V.hom f))) := by
  change ((smallEtaleDirectImagePresheaf f).obj (I.X i)).obj (op V) = _
  simpa only [smallEtaleDirectImagePresheaf, Functor.comp_obj, ObjectProperty.ι_obj] using
    smallEtaleDirectImage_obj_obj f (I.X i) V

/-- The differential is the original sheaf differential on the actual base-change object. -/
theorem smallEtaleRelativeSectionsComplex_d (I : CochainComplex
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ℤ) (V : Y.Etale) (i j : ℤ) :
    (smallEtaleRelativeSectionsComplex f I V).d i j =
      (I.d i j).hom.app (op ((etaleBaseChange f).obj V)) := by
  change ((smallEtaleDirectImagePresheaf f).map (I.d i j)).app (op V) = _
  simpa only [smallEtaleDirectImagePresheaf, Functor.comp_map, ObjectProperty.ι_map] using
    smallEtaleDirectImage_map_app f (I.d i j) V

/-- Restriction of the sections complex along an actual small étale arrow on the target. -/
def smallEtaleRelativeSectionsRestriction (I : CochainComplex
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ℤ) {U V : Y.Etale} (g : U ⟶ V) :
    smallEtaleRelativeSectionsComplex f I V ⟶ smallEtaleRelativeSectionsComplex f I U :=
  (((CategoryTheory.evaluation Y.Etaleᵒᵖ AddCommGrpCat.{w}).map g.op).mapHomologicalComplex
    (ComplexShape.up ℤ)).app (smallEtaleDirectImagePresheafComplex f I)

/-- Each degree restricts along the literal base change of the target arrow. -/
theorem smallEtaleRelativeSectionsRestriction_f (I : CochainComplex
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ℤ) {U V : Y.Etale} (g : U ⟶ V) (i : ℤ) :
    (smallEtaleRelativeSectionsRestriction f I g).f i =
      (I.X i).obj.map ((etaleBaseChange f).map g).op := by
  unfold smallEtaleRelativeSectionsRestriction
  change (((smallEtaleDirectImagePresheaf f).obj (I.X i)).map g.op) = _
  simpa only [smallEtaleDirectImagePresheaf, Functor.comp_obj, ObjectProperty.ι_obj] using
    smallEtaleDirectImage_obj_map f (I.X i) g

private def smallEtaleRelativeHomologyEvaluationIso (I : CochainComplex
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ℤ) (degree : ℤ) (V : Y.Etale) :
    ((smallEtaleDirectImagePresheafComplex f I).homology degree).obj (op V) ≅
      (smallEtaleRelativeSectionsComplex f I V).homology degree :=
  (((smallEtaleDirectImagePresheafComplex f I).sc degree).mapHomologyIso
    ((CategoryTheory.evaluation Y.Etaleᵒᵖ AddCommGrpCat.{w}).obj (op V))).symm

section Model

variable
  [HasDerivedCategory.{wX} (Sheaf X.smallEtaleTopology AddCommGrpCat.{w})]
  [HasDerivedCategory.{wP} (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w})]

/-- On a K-injective model the relative hypercohomology presheaf is cohomology of
the literal direct-image presheaf complex. -/
def smallEtaleRelativeHypercohomologyModelIso (I : CochainComplex
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ℤ) [I.IsKInjective] (degree : ℤ) :
    (smallEtaleRelativeHypercohomology f degree).obj (DerivedCategory.Q.obj I) ≅
      (smallEtaleDirectImagePresheafComplex f I).homology degree := by
  let shape := ComplexShape.up ℤ
  let P : Sheaf X.smallEtaleTopology AddCommGrpCat.{w} ⥤ Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w} :=
    smallEtaleDirectImagePresheaf f
  let qX := DerivedCategory.Qh (C := Sheaf X.smallEtaleTopology AddCommGrpCat.{w})
  let qP := DerivedCategory.Qh (C := Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w})
  let W := HomotopyCategory.quasiIso (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) shape
  let F := P.mapHomotopyCategory shape ⋙ qP
  let R := F.totalRightDerived qX W
  let η := F.totalRightDerivedUnit qX W
  let Iq := (HomotopyCategory.quotient (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) shape).obj I
  let : IsIso (η.app Iq) :=
    Functor.isIso_rightDerivedUnit_app_of_isKInjective F qX R η I
  let model := R.mapIso
      ((DerivedCategory.quotientCompQhIso (Sheaf X.smallEtaleTopology AddCommGrpCat.{w})).app I).symm ≪≫
    (asIso (η.app Iq)).symm ≪≫
    qP.mapIso ((P.mapHomotopyCategoryFactors shape).app I) ≪≫
    (DerivedCategory.quotientCompQhIso (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w})).app
      (smallEtaleDirectImagePresheafComplex f I)
  unfold smallEtaleRelativeHypercohomology smallEtaleRightDerivedDirectImagePresheaf
  exact (DerivedCategory.homologyFunctor (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w}) degree).mapIso model ≪≫
    (DerivedCategory.homologyFunctorFactors (Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w}) degree).app _

/-- Relative hypercohomology evaluates to the cohomology of the actual sections complex
on the base-change object. -/
def smallEtaleRelativeHypercohomologyAtIso (I : CochainComplex
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ℤ) [I.IsKInjective] (degree : ℤ) (V : Y.Etale) :
    ((smallEtaleRelativeHypercohomology f degree).obj (DerivedCategory.Q.obj I)).obj (op V) ≅
      (smallEtaleRelativeSectionsComplex f I V).homology degree :=
  ((CategoryTheory.evaluation Y.Etaleᵒᵖ AddCommGrpCat.{w}).obj (op V)).mapIso
    (smallEtaleRelativeHypercohomologyModelIso f I degree) ≪≫
    smallEtaleRelativeHomologyEvaluationIso f I degree V

/-- The evaluated comparison carries each presheaf restriction to cohomology of the literal
restriction on the K-injective model. -/
theorem smallEtaleRelativeHypercohomologyAtIso_restriction (I : CochainComplex
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{w}) ℤ) [I.IsKInjective] (degree : ℤ)
    {U V : Y.Etale} (g : U ⟶ V) :
    ((smallEtaleRelativeHypercohomology f degree).obj (DerivedCategory.Q.obj I)).map g.op ≫
        (smallEtaleRelativeHypercohomologyAtIso f I degree U).hom =
      (smallEtaleRelativeHypercohomologyAtIso f I degree V).hom ≫
        HomologicalComplex.homologyMap (smallEtaleRelativeSectionsRestriction f I g) degree := by
  let e := smallEtaleRelativeHypercohomologyModelIso f I degree
  have he : ((smallEtaleDirectImagePresheafComplex f I).homology degree).map g.op ≫
        (smallEtaleRelativeHomologyEvaluationIso f I degree U).hom =
      (smallEtaleRelativeHomologyEvaluationIso f I degree V).hom ≫
        HomologicalComplex.homologyMap (smallEtaleRelativeSectionsRestriction f I g) degree := by
    let E := CategoryTheory.evaluation Y.Etaleᵒᵖ AddCommGrpCat.{w}
    let S := (smallEtaleDirectImagePresheafComplex f I).sc degree
    change (E.map g.op).app S.homology ≫ (S.mapHomologyIso (E.obj (op U))).inv =
      (S.mapHomologyIso (E.obj (op V))).inv ≫ ShortComplex.homologyMap (S.mapNatTrans (E.map g.op))
    rw [NatTrans.app_homology (E.map g.op) S]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change ((smallEtaleRelativeHypercohomology f degree).obj (DerivedCategory.Q.obj I)).map g.op ≫
      (e.hom.app (op U) ≫ (smallEtaleRelativeHomologyEvaluationIso f I degree U).hom) =
    (e.hom.app (op V) ≫ (smallEtaleRelativeHomologyEvaluationIso f I degree V).hom) ≫
      HomologicalComplex.homologyMap (smallEtaleRelativeSectionsRestriction f I g) degree
  rw [← Category.assoc, e.hom.naturality g.op, Category.assoc, he, Category.assoc]

end Model

end AlgebraicGeometry.Scheme.DerivedSections
