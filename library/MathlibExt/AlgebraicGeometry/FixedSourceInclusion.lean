/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VirtualLocalizationModels
public import MathlibExt.AlgebraicGeometry.FixedWeightDifferential

/-!
# Inclusion of the fixed two-term obstruction complex

A square of bundle maps yields a comparison from the cone of the fixed differential to the
pullback of the original cone. The two components agree with the original summand inclusions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HomologicalComplex CochainComplex CochainComplex.HomComplex

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.FixedSourceInclusion

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D]
    (H : C ⥤ D) [H.Additive] {A B : C} {U V : D}
    (f : A ⟶ B) (g : U ⟶ V) (a : U ⟶ H.obj A) (b : V ⟶ H.obj B)
    (e : g ≫ b = a ≫ H.map f)

private abbrev S (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C] :=
  CochainComplex.singleFunctor C (0 : ℤ)

private abbrev liftSingle (a : U ⟶ H.obj A) :
    (S D).obj U ⟶ (H.mapHomologicalComplex (.up ℤ)).obj ((S C).obj A) :=
  (S D).map a ≫ (singleMapHomologicalComplex H (.up ℤ) 0).inv.app A

include e in
private lemma square :
    (S D).map g ≫ liftSingle H b =
      liftSingle H a ≫ (H.mapHomologicalComplex (.up ℤ)).map ((S C).map f) := by
  have h := (singleMapHomologicalComplex H (.up ℤ) 0).inv.naturality f
  simp only [CategoryTheory.Functor.comp_map] at h
  unfold liftSingle
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, e, CategoryTheory.Functor.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg ((S D).map a ≫ ·) h

private lemma liftSingle_f :
    (singleObjXSelf (.up ℤ) 0 U).inv ≫ (liftSingle H a).f 0 =
      a ≫ H.map (singleObjXSelf (.up ℤ) 0 A).inv := by
  unfold liftSingle S CochainComplex.singleFunctor
  rw [comp_f, single_map_f_self, singleMapHomologicalComplex_inv_app_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private abbrev mapped := (H.mapHomologicalComplex (.up ℤ)).map ((S C).map f)

variable [HasBinaryBiproducts C] [HasBinaryBiproducts D]

private def comparison (e : g ≫ b = a ≫ H.map f) :
    mappingCone ((S D).map g) ⟶ (H.mapHomologicalComplex (.up ℤ)).obj
      (mappingCone ((S C).map f)) :=
  mappingCone.map ((S D).map g) (mapped H f) (liftSingle H a) (liftSingle H b)
    (square H f g a b e) ≫
    (mappingCone.mapHomologicalComplexIso ((S C).map f) H).inv

omit [HasZeroObject D] in
private lemma inv_inl (φ : (S C).obj A ⟶ (S C).obj B) :
    (mappingCone.inl ((H.mapHomologicalComplex (.up ℤ)).map φ)).v 0 (-1) (by omega) ≫
      (mappingCone.mapHomologicalComplexIso φ H).inv.f (-1) =
        H.map ((mappingCone.inl φ).v 0 (-1) (by omega)) := by
  change _ ≫ (mappingCone.mapHomologicalComplexXIso' φ H (-1) 0 (by omega)).inv = _
  rw [mappingCone.mapHomologicalComplexXIso'_inv, Preadditive.comp_add,
    mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]

omit [HasZeroObject D] in
private lemma inv_inr (φ : (S C).obj A ⟶ (S C).obj B) :
    (mappingCone.inr ((H.mapHomologicalComplex (.up ℤ)).map φ)).f 0 ≫
      (mappingCone.mapHomologicalComplexIso φ H).inv.f 0 =
        H.map ((mappingCone.inr φ).f 0) := by
  change _ ≫ (mappingCone.mapHomologicalComplexXIso' φ H 0 1 rfl).inv = _
  rw [mappingCone.mapHomologicalComplexXIso'_inv, Preadditive.comp_add,
    mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_comp, zero_add]

private lemma comparison_zero :
    ((singleObjXSelf (.up ℤ) 0 V).inv ≫ (mappingCone.inr ((S D).map g)).f 0) ≫
      (comparison H f g a b e).f 0 =
    b ≫ H.map ((singleObjXSelf (.up ℤ) 0 B).inv ≫ (mappingCone.inr ((S C).map f)).f 0) := by
  rw [comparison, mappingCone.map, comp_f, Category.assoc, mappingCone.inr_f_desc_f_assoc,
    comp_f, Category.assoc, inv_inr, ← Category.assoc, liftSingle_f,
    Category.assoc, CategoryTheory.Functor.map_comp]

private lemma comparison_negative :
    ((singleObjXSelf (.up ℤ) 0 U).inv ≫
      (mappingCone.inl ((S D).map g)).v 0 (-1) (by omega)) ≫
      (comparison H f g a b e).f (-1) =
    a ≫ H.map ((singleObjXSelf (.up ℤ) 0 A).inv ≫
      (mappingCone.inl ((S C).map f)).v 0 (-1) (by omega)) := by
  rw [comparison, mappingCone.map, comp_f, Category.assoc, mappingCone.inl_v_desc_f_assoc,
    Cochain.comp_v _ _ _ 0 0 (-1) (add_zero _) (by omega), Cochain.ofHom_v,
    Category.assoc, inv_inl, ← Category.assoc, liftSingle_f,
    Category.assoc, CategoryTheory.Functor.map_comp]

end MathlibExt.AlgebraicGeometry.FixedSourceInclusion

namespace WantedExt.AlgebraicGeometry.VirtualLocalizationSources

open CategoryTheory.MonObj MathlibExt.AlgebraicGeometry
open IntegralChowChernModels AlgebraicWeightBundleModels TorusFixedSchemeModels
open DerivedTwoTermObstructionModels EquivariantDerivedObstructionModels
open FixedDerivedObstructionMaps EquivariantPerfectObstructionTheoryModels
open EquivariantVirtualClassModels FixedSourceInclusion FixedWeightDifferential

/-- The native inclusion is fixed in both original nonzero cochain degrees. -/
@[nolint defsWithUnderscore]
public def actual_fixed_source_inclusion (X : Over base) [ModObj Gm X]
    (E : EquivariantPOT X) (F : SchemeData) (i : F.scheme ⟶ X)
    (hi : FixedPoint Gm X i) (W : FixedTerms E.terms i hi)
    (B : FixedBundleData E.terms i hi W) : FixedSourceData E.terms i hi W B := by
  let H := Scheme.Modules.pullback i.left
  let d := E.terms.obstruction.model.differential
  have e := fixed_inclusion W.negative W.degreeZero d E.terms.differential
  exact
    { map := comparison H d W.fixedDifferential W.negative.fixedInclusion
        W.degreeZero.fixedInclusion e
      zero := comparison_zero H d W.fixedDifferential W.negative.fixedInclusion
        W.degreeZero.fixedInclusion e
      negative := comparison_negative H d W.fixedDifferential W.negative.fixedInclusion
        W.degreeZero.fixedInclusion e }

end WantedExt.AlgebraicGeometry.VirtualLocalizationSources
