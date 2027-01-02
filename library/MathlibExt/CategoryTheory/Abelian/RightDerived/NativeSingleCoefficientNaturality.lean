/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeInjectiveSingleComputation
public import MathlibExt.Algebra.Homology.Embedding.NonnegativeExtensionCoefficientNaturality

/-!
# Original coefficients in the native injective single computation

The native injective-model and single-object homology computations preserve an arbitrary
natural transformation of additive coefficient functors. The comparison uses the original
bounded-below right-derived unit, the original extension coordinates and the original
ordinary right-derived coefficient component.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.InjectiveResolution

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasInjectiveResolutions C] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives C] {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The native original injective-model computation preserves a possibly
noninvertible coefficient transformation. -/
theorem nativeCocomplexComputation_coefficient
    (α : F ⟶ G) {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj (nativeCocomplexPlus I))) ≫
        (nativeCocomplexComputation G I n).hom =
      (nativeCocomplexComputation F I n).hom ≫ (NatTrans.rightDerived α n).app X := by
  let K := nativeCocomplexPlus I
  let H := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let _ : IsIso (F.rightDerivedFunctorPlusUnit.app K) := isIso_unit_nativeCocomplex F I
  let _ : IsIso (G.rightDerivedFunctorPlusUnit.app K) := isIso_unit_nativeCocomplex G I
  let uF := H.mapIso (asIso (F.rightDerivedFunctorPlusUnit.app K))
  let uG := H.mapIso (asIso (G.rightDerivedFunctorPlusUnit.app K))
  let cF := CochainComplex.Plus.homologyQIso (F.mapCochainComplexPlus.obj K) (n : ℤ)
  let cG := CochainComplex.Plus.homologyQIso (G.mapCochainComplexPlus.obj K) (n : ℤ)
  let aF := mapNonnegativeExtendHomologyIso F I.cocomplex n
  let aG := mapNonnegativeExtendHomologyIso G I.cocomplex n
  let rF := (I.isoRightDerivedObj F n).inv
  let rG := (I.isoRightDerivedObj G n).inv
  let αQ := α.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K)
  let αK := α.mapCochainComplexPlus.app K
  let v := H.map αQ
  let p := H.map (DerivedCategory.Plus.Q.map αK)
  have hu : uF.hom ≫ v = p ≫ uG.hom :=
    (H.map_comp (F.rightDerivedFunctorPlusUnit.app K) αQ).symm.trans
      ((congrArg H.map (α.rightDerivedFunctorPlus_fac_app K)).trans
        (H.map_comp (DerivedCategory.Plus.Q.map αK) (G.rightDerivedFunctorPlusUnit.app K)))
  have hu' : v ≫ uG.inv = uF.inv ≫ p := by
    calc
      _ = uF.inv ≫ uF.hom ≫ v ≫ uG.inv := (uF.inv_hom_id_assoc (v ≫ uG.inv)).symm
      _ = uF.inv ≫ (uF.hom ≫ v) ≫ uG.inv :=
        congrArg (fun k => uF.inv ≫ k) (Category.assoc uF.hom v uG.inv).symm
      _ = uF.inv ≫ (p ≫ uG.hom) ≫ uG.inv :=
        congrArg (fun k => uF.inv ≫ k ≫ uG.inv) hu
      _ = uF.inv ≫ p ≫ uG.hom ≫ uG.inv :=
        congrArg (fun k => uF.inv ≫ k) (Category.assoc p uG.hom uG.inv)
      _ = uF.inv ≫ p ≫ 𝟙 _ := congrArg (fun k => uF.inv ≫ p ≫ k) uG.hom_inv_id
      _ = _ := congrArg (fun k => uF.inv ≫ k) (Category.comp_id p)
  let b := homologyMap αK.hom (n : ℤ)
  let w := homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) n
  let t := (NatTrans.rightDerived α n).app X
  have hc : p ≫ cG.hom = cF.hom ≫ b :=
    CochainComplex.Plus.homologyQIso_hom_naturality αK (n : ℤ)
  have ha : b ≫ aG.hom = aF.hom ≫ w := mapNonnegativeExtendHomologyIso_coefficient α I.cocomplex n
  have ht : t = (I.isoRightDerivedObj F n).hom ≫ w ≫ rG :=
    InjectiveResolution.rightDerived_app_eq α I n
  have hr : w ≫ rG = rF ≫ t :=
    ((I.isoRightDerivedObj F n).inv_hom_id_assoc (w ≫ rG)).symm.trans
      (congrArg (fun k => rF ≫ k) ht.symm)
  have hF : (nativeCocomplexComputation F I n).hom = uF.inv ≫ cF.hom ≫ aF.hom ≫ rF := rfl
  have hG : (nativeCocomplexComputation G I n).hom = uG.inv ≫ cG.hom ≫ aG.hom ≫ rG := rfl
  have postcompose {A B B' C₀ D₀ : D}
      {x : A ⟶ B} {y : B ⟶ C₀} {x' : A ⟶ B'} {y' : B' ⟶ C₀}
      (h : x ≫ y = x' ≫ y') (z : C₀ ⟶ D₀) :
      x ≫ y ≫ z = x' ≫ y' ≫ z :=
    (Category.assoc x y z).symm.trans
      ((congrArg (fun k => k ≫ z) h).trans (Category.assoc x' y' z))
  calc
    _ = v ≫ uG.inv ≫ cG.hom ≫ aG.hom ≫ rG := congrArg (fun k => v ≫ k) hG
    _ = uF.inv ≫ p ≫ cG.hom ≫ aG.hom ≫ rG := postcompose hu' (cG.hom ≫ aG.hom ≫ rG)
    _ = uF.inv ≫ cF.hom ≫ b ≫ aG.hom ≫ rG :=
      congrArg (fun k => uF.inv ≫ k) (postcompose hc (aG.hom ≫ rG))
    _ = uF.inv ≫ cF.hom ≫ aF.hom ≫ w ≫ rG :=
      congrArg (fun k => uF.inv ≫ cF.hom ≫ k) (postcompose ha rG)
    _ = uF.inv ≫ cF.hom ≫ aF.hom ≫ rF ≫ t :=
      congrArg (fun k => uF.inv ≫ cF.hom ≫ aF.hom ≫ k) hr
    _ = uF.inv ≫ cF.hom ≫ (aF.hom ≫ rF) ≫ t :=
      congrArg (fun k => uF.inv ≫ cF.hom ≫ k) (Category.assoc aF.hom rF t).symm
    _ = uF.inv ≫ (cF.hom ≫ aF.hom ≫ rF) ≫ t :=
      congrArg (fun k => uF.inv ≫ k) (Category.assoc cF.hom (aF.hom ≫ rF) t).symm
    _ = (uF.inv ≫ cF.hom ≫ aF.hom ≫ rF) ≫ t :=
      (Category.assoc uF.inv (cF.hom ≫ aF.hom ≫ rF) t).symm
    _ = _ := congrArg (fun k => k ≫ t) hF.symm

/-- The actual native single-object computation preserves the original ordinary
right-derived coefficient transformation. -/
theorem nativeSingleComputation_coefficient
    (α : F ⟶ G) {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≫
        (nativeSingleComputation G I n).hom =
      (nativeSingleComputation F I n).hom ≫ (NatTrans.rightDerived α n).app X := by
  let H := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  have h₁ := congrArg H.map (α.rightDerivedFunctorPlus.naturality (nativeSingleModelIso I).hom)
  simp only [Functor.map_comp] at h₁
  have h₂ := nativeCocomplexComputation_coefficient α I n
  change _ ≫ (H.map (G.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫
      (nativeCocomplexComputation G I n).hom) =
    (H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫
      (nativeCocomplexComputation F I n).hom) ≫ _
  calc
    _ = (H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫
        H.map (α.rightDerivedFunctorPlus.app
          (DerivedCategory.Plus.Q.obj (nativeCocomplexPlus I)))) ≫
        (nativeCocomplexComputation G I n).hom := by
      simpa only [Category.assoc] using congrArg
        (fun v => v ≫ (nativeCocomplexComputation G I n).hom) h₁.symm
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun v => H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫ v) h₂

end CategoryTheory.InjectiveResolution
