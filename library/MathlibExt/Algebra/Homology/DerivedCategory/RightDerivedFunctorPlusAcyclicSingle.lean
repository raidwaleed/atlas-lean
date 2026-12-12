/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedInjectiveRightDerivedPlusComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionPlusSingleModel
public import MathlibExt.Algebra.Homology.CochainComplex.PlusSingle
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
meta import Lean.Elab.Tactic.Omega

/-!
# The derived unit on acyclic single objects

Let `F : C → D` be an additive left exact functor between abelian categories,
with enough injectives in `C` and chosen derived categories for `C` and `D`.
If every positive ordinary right-derived functor of `F` vanishes on `X`, the
bounded-below derived unit on the single complex `X[0]` is an isomorphism.

Positive degrees use the ordinary-derived singleton comparison, degree zero
uses structural left exactness, and negative degrees use the same injective
resolution model. The result also holds on every shift of this single object.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe u v u' v' w w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

private theorem mapped_single_cohomology_isZero (X : C) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj
      (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj
        ((CochainComplex.Plus.singleFunctor C 0).obj X)))) := by
  let M : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj X
  let L : CochainComplex D ℤ := (F.mapHomologicalComplex (.up ℤ)).obj M
  have h : IsZero (L.homology i) := by
    rcases lt_or_gt_of_ne hi with hi | hi
    · letI : CochainComplex.IsStrictlyGE L 0 :=
        (CochainComplex.isStrictlyGE_iff L 0).2 (fun j hj =>
          F.map_isZero (CochainComplex.isZero_of_isStrictlyGE M 0 j hj))
      exact CochainComplex.isZero_of_isGE L 0 i hi
    · letI : CochainComplex.IsStrictlyLE L 0 :=
        (CochainComplex.isStrictlyLE_iff L 0).2 (fun j hj =>
          F.map_isZero (CochainComplex.isZero_of_isStrictlyLE M 0 j hj))
      exact CochainComplex.isZero_of_isLE L 0 i hi
  exact IsZero.of_iso h ((DerivedCategory.homologyFunctorFactors D i).app L)

private theorem rightDerived_single_negative_isZero (X : C) (i : ℤ) (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj
      (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((CochainComplex.Plus.singleFunctor C 0).obj X)))) := by
  let I := injectiveResolution X
  let K := (CochainComplex.Plus.singleFunctor C 0).obj X
  let J : CochainComplex.Plus C := I.cochainPlusModel
  let u : K ⟶ J := I.plusModelUnit
  letI : QuasiIso u.hom := by
    change QuasiIso I.ι'
    infer_instance
  letI : ∀ j : ℤ, Injective (J.obj.X j) := fun j => by
    change Injective (I.cochainComplex.X j)
    infer_instance
  let L : CochainComplex D ℤ := (F.mapHomologicalComplex (.up ℤ)).obj J.obj
  letI : CochainComplex.IsStrictlyGE L 0 := by
    apply (CochainComplex.isStrictlyGE_iff L 0).2
    intro j hj
    change IsZero (F.obj (I.cochainComplex.X j))
    exact F.map_isZero (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 j hj)
  exact IsZero.of_iso (CochainComplex.isZero_of_isGE L 0 i hi)
    (F.boundedInjectiveModelRightDerivedPlusCohomologyIso u i).symm

/-- Left exactness and vanishing of the positive ordinary derived functors make the
literal bounded-derived unit on `X` placed in degree zero invertible. -/
theorem isIso_rightDerivedFunctorPlusUnit_single_of_acyclic
    [PreservesFiniteLimits F] (X : C)
    (hX : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj X)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app
      ((CochainComplex.Plus.singleFunctor C 0).obj X)) := by
  apply (DerivedCategory.Plus.isIso_iff _).2
  intro i
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · apply IsZero.isIso
    · exact mapped_single_cohomology_isZero F X i (ne_of_lt hi)
    · exact rightDerived_single_negative_isZero F X i hi
  · let K := (CochainComplex.Plus.singleFunctor C 0).obj X
    let J := (HomotopyCategory.Plus.quotient C).obj K
    let H := DerivedCategory.Plus.homologyFunctor D 0
    let R := F.rightDerivedFunctorPlus
    let QD : HomotopyCategory.Plus D ⥤ DerivedCategory.Plus D := DerivedCategory.Plus.Qh
    let a := (DerivedCategory.Plus.quotientCompQhIso D).app (F.mapCochainComplexPlus.obj K)
    let b := F.quotientCompMapHomotopyCategoryPlusIso.app K
    let c := (DerivedCategory.Plus.quotientCompQhIso C).app K
    let u := F.rightDerivedFunctorPlusUnit.app K
    let t := F.rightDerivedFunctorPlusUnith.app J
    let v := QD.map b.inv
    let w := R.map c.hom
    have hu : u = a.inv ≫ v ≫ t ≫ w := F.rightDerivedFunctorPlusUnit_app K
    have ht : IsIso (H.map t) := F.isIso_rightDerivedFunctorPlusUnit_single_homology_zero X
    let et := @CategoryTheory.asIso D _ _ _ (H.map t) ht
    let e := H.mapIso a.symm ≪≫ H.mapIso (QD.mapIso b.symm) ≪≫ et ≪≫ H.mapIso (R.mapIso c)
    have hMap : H.map u = e.hom :=
      Eq.trans (congrArg H.map hu)
        (Eq.trans (H.map_comp a.inv (v ≫ t ≫ w))
          (Eq.trans (congrArg (fun k => H.map a.inv ≫ k) (H.map_comp v (t ≫ w)))
            (congrArg (fun k => H.map a.inv ≫ H.map v ≫ k) (H.map_comp t w))))
    change IsIso (H.map u)
    exact Eq.mpr (congrArg (fun k => IsIso k) hMap) e.isIso_hom
  · have ht : IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
          ((CochainComplex.Plus.singleFunctor C 0).obj X)))) := by
      let n : ℕ := i.toNat - 1
      have hn : ((n + 1 : ℕ) : ℤ) = i := by omega
      rw [← hn]
      let e := (DerivedCategory.Plus.homologyFunctor D ((n + 1 : ℕ) : ℤ)).mapIso
        (F.rightDerivedFunctorPlus.mapIso (InjectiveResolution.singlePlusInputIso X)) ≪≫
          (F.rightDerivedFunctorPlusSingleIso (n + 1)).app X
      exact IsZero.of_iso (hX n) e
    apply IsZero.isIso
    · exact mapped_single_cohomology_isZero F X i (ne_of_gt hi)
    · exact ht

/-- The same derived unit is invertible on every shifted single complex of an acyclic object. -/
theorem isIso_rightDerivedFunctorPlusUnit_shift_single_of_acyclic
    [PreservesFiniteLimits F] (X : C)
    (hX : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj X)) (s : ℤ) :
    IsIso (F.rightDerivedFunctorPlusUnit.app
      (((CochainComplex.Plus.singleFunctor C 0).obj X)⟦s⟧)) := by
  letI := F.isIso_rightDerivedFunctorPlusUnit_single_of_acyclic X hX
  rw [NatTrans.app_shift F.rightDerivedFunctorPlusUnit s]
  infer_instance

/-- Placing an acyclic coefficient object in any integer degree preserves invertibility
of the literal derived unit; the comparison uses the native single-family shift. -/
theorem isIso_rightDerivedFunctorPlusUnit_single_degree_of_acyclic
    [PreservesFiniteLimits F] (X : C)
    (hX : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj X)) (b : ℤ) :
    IsIso (F.rightDerivedFunctorPlusUnit.app
      ((CochainComplex.Plus.singleFunctor C b).obj X)) := by
  let A := ((CochainComplex.Plus.singleFunctor C 0).obj X)⟦(-b)⟧
  let B := (CochainComplex.Plus.singleFunctor C b).obj X
  let e : A ≅ B := ((CochainComplex.Plus.singleFunctors C).shiftIso
    (-b) b 0 (by omega)).app X
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app A) :=
    F.isIso_rightDerivedFunctorPlusUnit_shift_single_of_acyclic X hX (-b)
  let L := F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q
  let R := DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus
  have h : L.map e.hom ≫ F.rightDerivedFunctorPlusUnit.app B =
      F.rightDerivedFunctorPlusUnit.app A ≫ R.map e.hom :=
    F.rightDerivedFunctorPlusUnit.naturality e.hom
  letI : IsIso (L.map e.hom ≫ F.rightDerivedFunctorPlusUnit.app B) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (L.map e.hom) (F.rightDerivedFunctorPlusUnit.app B)

/-- A bounded-below complex supported in one degree has invertible derived unit when
its coefficient in that degree is acyclic for the functor. -/
theorem isIso_rightDerivedFunctorPlusUnit_of_single_support
    [PreservesFiniteLimits F] (K : CochainComplex.Plus C) (b : ℤ)
    [K.obj.IsStrictlyGE b] [K.obj.IsStrictlyLE b]
    (hK : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj (K.obj.X b))) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨M, ⟨e⟩⟩ := K.obj.exists_iso_single b
  let ec : K.obj.X b ≅ M := (HomologicalComplex.eval C (.up ℤ) b).mapIso e ≪≫
    HomologicalComplex.singleObjXSelf (.up ℤ) b M
  have hM : ∀ n : ℕ, IsZero ((F.rightDerived (n + 1)).obj M) := fun n =>
    IsZero.of_iso (hK n) ((F.rightDerived (n + 1)).mapIso ec).symm
  let eK : K ≅ (CochainComplex.Plus.singleFunctor C b).obj M :=
    (CochainComplex.Plus.ι C).preimageIso e
  let L := F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q
  let R := DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus
  letI := F.isIso_rightDerivedFunctorPlusUnit_single_degree_of_acyclic M hM b
  have h : L.map eK.hom ≫ F.rightDerivedFunctorPlusUnit.app _ =
      F.rightDerivedFunctorPlusUnit.app K ≫ R.map eK.hom :=
    F.rightDerivedFunctorPlusUnit.naturality eK.hom
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫ R.map eK.hom) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_right (F.rightDerivedFunctorPlusUnit.app K) (R.map eK.hom)

end CategoryTheory.Functor
