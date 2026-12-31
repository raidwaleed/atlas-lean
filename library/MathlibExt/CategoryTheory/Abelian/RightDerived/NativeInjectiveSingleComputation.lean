/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionPlusSingleModel
public import MathlibExt.Algebra.Homology.Embedding.NonnegativeExtensionCoefficientIso
public import MathlibExt.Algebra.Homology.DerivedCategory.PlusHomologyFactors
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Tactic

/-!
# Ordinary right derivation from the native injective single model

The original injective-resolution augmentation extends by zero to a quasi-isomorphism
from the native degree-zero single complex. Its target is degreewise injective, so the
native bounded-below right-derived unit is invertible without a coefficient acyclicity
or exactness assumption. Native homology charts compute ordinary right derivation and
preserve original resolution lifts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasInjectiveResolutions C] [HasDerivedCategory C] [HasDerivedCategory D]

/-- The degree-zero terms of chosen injective resolutions supply enough injectives. -/
theorem enoughInjectivesOfResolutions : EnoughInjectives C :=
  { presentation := fun X => ⟨{
      J := (injectiveResolution X).cocomplex.X 0
      injective := inferInstance
      f := (injectiveResolution X).ι.f 0
      mono := mono_of_isLimit_fork (injectiveResolution X).isLimitKernelFork }⟩ }

attribute [local instance] enoughInjectivesOfResolutions

namespace InjectiveResolution

/-- The original zero-extended injective cocomplex, with its native lower bound. -/
def nativeCocomplexPlus {X : C} (I : InjectiveResolution X) : CochainComplex.Plus C :=
  I.cochainPlusModel

/-- The original extended cochain lift between chosen injective resolutions. -/
def nativeCocomplexPlusMap {X Y : C} (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) : nativeCocomplexPlus I ⟶ nativeCocomplexPlus J :=
  ObjectProperty.homMk (extendMap φ ComplexShape.embeddingUpNat)

/-- Native single complexes bundled in the bounded-below category. -/
def nativeSingleCochainFunctor : C ⥤ CochainComplex.Plus C :=
  (CochainComplex.plus C).lift (CochainComplex.singleFunctor C (0 : ℤ))
    (fun _ => ⟨0, inferInstance⟩)

/-- The native localization comparison for the original degree-zero single. -/
def nativeSingleLocalizationIso (X : C) :
    DerivedCategory.Plus.Q.obj (nativeSingleCochainFunctor.obj X) ≅
      (DerivedCategory.Plus.singleFunctor C 0).obj X :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.Plus.QCompιIso C).app (nativeSingleCochainFunctor.obj X) ≪≫
      ((DerivedCategory.Plus.singleFunctorιIso C 0).app X).symm)

/-- The original augmentation from the single complex to its extended injective model. -/
def nativeSingleAugmentation {X : C} (I : InjectiveResolution X) :
    nativeSingleCochainFunctor.obj X ⟶ nativeCocomplexPlus I :=
  I.plusModelUnit

theorem nativeSingleAugmentation_quasiIso {X : C} (I : InjectiveResolution X) :
    QuasiIso (nativeSingleAugmentation I).hom :=
  inferInstanceAs (QuasiIso I.ι')

theorem nativeSingleAugmentation_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    nativeSingleCochainFunctor.map f ≫ nativeSingleAugmentation J =
      nativeSingleAugmentation I ≫ nativeCocomplexPlusMap I J φ := by
  let g : InjectiveResolution.Hom I J f :=
    ⟨φ, by
      exact hφ.trans
        (congrArg (fun t => t ≫ J.ι.f 0) (CochainComplex.single₀_map_f_zero f)).symm⟩
  exact (plusModelUnit_naturality g).symm

private theorem nativeSingleLocalizationIso_inv_naturality {X Y : C} (f : X ⟶ Y) :
    (DerivedCategory.Plus.singleFunctor C 0).map f ≫ (nativeSingleLocalizationIso Y).inv =
      (nativeSingleLocalizationIso X).inv ≫ DerivedCategory.Plus.Q.map
        (nativeSingleCochainFunctor.map f) := by
  have h : DerivedCategory.Plus.Q.map (nativeSingleCochainFunctor.map f) ≫
      (nativeSingleLocalizationIso Y).hom =
    (nativeSingleLocalizationIso X).hom ≫ (DerivedCategory.Plus.singleFunctor C 0).map f := by
    apply DerivedCategory.Plus.ι.map_injective
    simp only [nativeSingleLocalizationIso, Functor.preimageIso_hom, Functor.map_preimage,
      Functor.map_comp]
    let m := nativeSingleCochainFunctor.map f
    let QI := DerivedCategory.Plus.QCompιIso C
    let SI := DerivedCategory.Plus.singleFunctorιIso C 0
    let p := (DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.ι).map m
    let u := (CochainComplex.Plus.ι C ⋙ DerivedCategory.Q).map m
    let w := (DerivedCategory.Plus.singleFunctor C 0 ⋙ DerivedCategory.Plus.ι).map f
    let aX := QI.hom.app (nativeSingleCochainFunctor.obj X)
    let aY := QI.hom.app (nativeSingleCochainFunctor.obj Y)
    let bX := SI.inv.app X
    let bY := SI.inv.app Y
    have hQ : p ≫ aY = aX ≫ u := QI.hom.naturality m
    have hS : u ≫ bY = bX ≫ w := SI.inv.naturality f
    change p ≫ (aY ≫ bY) = (aX ≫ bX) ≫ w
    calc
      _ = (p ≫ aY) ≫ bY := (Category.assoc p aY bY).symm
      _ = (aX ≫ u) ≫ bY := congrArg (fun t => t ≫ bY) hQ
      _ = aX ≫ (u ≫ bY) := Category.assoc aX u bY
      _ = aX ≫ (bX ≫ w) := congrArg (fun t => aX ≫ t) hS
      _ = _ := (Category.assoc aX bX w).symm
  calc
    _ = (nativeSingleLocalizationIso X).inv ≫
        ((nativeSingleLocalizationIso X).hom ≫
          (DerivedCategory.Plus.singleFunctor C 0).map f) ≫
        (nativeSingleLocalizationIso Y).inv := by simp [Category.assoc]
    _ = (nativeSingleLocalizationIso X).inv ≫
        (DerivedCategory.Plus.Q.map (nativeSingleCochainFunctor.map f) ≫
          (nativeSingleLocalizationIso Y).hom) ≫
        (nativeSingleLocalizationIso Y).inv := by rw [← h]
    _ = _ := by simp [Category.assoc]

/-- The actual original single object and its localized injective cocomplex are isomorphic. -/
def nativeSingleModelIso {X : C} (I : InjectiveResolution X) :
    (DerivedCategory.Plus.singleFunctor C 0).obj X ≅
      DerivedCategory.Plus.Q.obj (nativeCocomplexPlus I) := by
  let j := nativeSingleAugmentation I
  have : IsIso (DerivedCategory.Plus.Q.map j) :=
    inferInstanceAs (IsIso (DerivedCategory.Plus.Q.map I.plusModelUnit))
  exact (nativeSingleLocalizationIso X).symm ≪≫ asIso (DerivedCategory.Plus.Q.map j)

theorem nativeSingleModelIso_hom_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    (DerivedCategory.Plus.singleFunctor C 0).map f ≫ (nativeSingleModelIso J).hom =
      (nativeSingleModelIso I).hom ≫ DerivedCategory.Plus.Q.map (nativeCocomplexPlusMap I J φ) := by
  let Q := DerivedCategory.Plus.Q (C := C)
  let p := (DerivedCategory.Plus.singleFunctor C 0).map f
  let q := Q.map (nativeSingleCochainFunctor.map f)
  let jI := Q.map (nativeSingleAugmentation I)
  let jJ := Q.map (nativeSingleAugmentation J)
  let aI := (nativeSingleLocalizationIso X).inv
  let aJ := (nativeSingleLocalizationIso Y).inv
  let t := Q.map (nativeCocomplexPlusMap I J φ)
  have ha : p ≫ aJ = aI ≫ q := nativeSingleLocalizationIso_inv_naturality f
  have hj : q ≫ jJ = jI ≫ t :=
    (Q.map_comp (nativeSingleCochainFunctor.map f) (nativeSingleAugmentation J)).symm.trans
      ((congrArg Q.map (nativeSingleAugmentation_naturality f I J φ hφ)).trans
        (Q.map_comp (nativeSingleAugmentation I) (nativeCocomplexPlusMap I J φ)))
  change p ≫ (aJ ≫ jJ) = (aI ≫ jI) ≫ t
  calc
    _ = (p ≫ aJ) ≫ jJ := (Category.assoc p aJ jJ).symm
    _ = (aI ≫ q) ≫ jJ := congrArg (fun k => k ≫ jJ) ha
    _ = aI ≫ (q ≫ jJ) := Category.assoc aI q jJ
    _ = aI ≫ (jI ≫ t) := congrArg (fun k => aI ≫ k) hj
    _ = _ := (Category.assoc aI jI t).symm

variable (F : C ⥤ D) [F.Additive]

/-- The native right-derived unit is invertible on the genuinely injective original model. -/
theorem isIso_unit_nativeCocomplex {X : C} (I : InjectiveResolution X) :
    IsIso (F.rightDerivedFunctorPlusUnit.app (nativeCocomplexPlus I)) := by
  exact I.plusModelUnit_isIso F

/-- Native bounded-below derivation of the original injective model computes ordinary
right derivation, with no acyclic-comparison theorem in its construction. -/
def nativeCocomplexComputation {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).obj
        (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (nativeCocomplexPlus I))) ≅
      (F.rightDerived n).obj X := by
  let K := nativeCocomplexPlus I
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app K) := isIso_unit_nativeCocomplex F I
  exact ((DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
      (asIso (F.rightDerivedFunctorPlusUnit.app K))).symm ≪≫
    CochainComplex.Plus.homologyQIso (F.mapCochainComplexPlus.obj K) (n : ℤ) ≪≫
    mapNonnegativeExtendHomologyIso F I.cocomplex n ≪≫ (I.isoRightDerivedObj F n).symm

/-- The native model computation preserves the actual original resolution lift. -/
theorem nativeCocomplexComputation_hom_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (F.rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (nativeCocomplexPlusMap I J φ))) ≫
        (nativeCocomplexComputation F J n).hom =
      (nativeCocomplexComputation F I n).hom ≫ (F.rightDerived n).map f := by
  let H := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  let ψ := nativeCocomplexPlusMap I J φ
  let KI := nativeCocomplexPlus I
  let KJ := nativeCocomplexPlus J
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app KI) := isIso_unit_nativeCocomplex F I
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app KJ) := isIso_unit_nativeCocomplex F J
  let uI := H.mapIso (asIso (F.rightDerivedFunctorPlusUnit.app KI))
  let uJ := H.mapIso (asIso (F.rightDerivedFunctorPlusUnit.app KJ))
  let cI := CochainComplex.Plus.homologyQIso (F.mapCochainComplexPlus.obj KI) (n : ℤ)
  let cJ := CochainComplex.Plus.homologyQIso (F.mapCochainComplexPlus.obj KJ) (n : ℤ)
  let aI := mapNonnegativeExtendHomologyIso F I.cocomplex n
  let aJ := mapNonnegativeExtendHomologyIso F J.cocomplex n
  let rI := (I.isoRightDerivedObj F n).inv
  let rJ := (J.isoRightDerivedObj F n).inv
  have hu := congrArg H.map (F.rightDerivedFunctorPlusUnit.naturality ψ)
  simp only [Functor.map_comp] at hu
  change H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map ψ)) ≫ uJ.hom =
    uI.hom ≫ H.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ψ)) at hu
  have hu' : H.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ψ)) ≫ uJ.inv =
      uI.inv ≫ H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map ψ)) := by
    calc
      _ = uI.inv ≫ (uI.hom ≫
          H.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ψ))) ≫ uJ.inv :=
        by simp [Category.assoc]
      _ = uI.inv ≫
          (H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map ψ)) ≫ uJ.hom) ≫
          uJ.inv := by rw [← hu]
      _ = _ := by simp [Category.assoc]
  let v := H.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ψ))
  let p := H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map ψ))
  let b := HomologicalComplex.homologyMap (F.mapCochainComplexPlus.map ψ).hom (n : ℤ)
  let w := HomologicalComplex.homologyMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n
  let t := (F.rightDerived n).map f
  have hc : p ≫ cJ.hom = cI.hom ≫ b :=
    CochainComplex.Plus.homologyQIso_hom_naturality (F.mapCochainComplexPlus.map ψ) (n : ℤ)
  have ha : b ≫ aJ.hom = aI.hom ≫ w := mapNonnegativeExtendHomologyIso_hom_naturality F φ n
  have hr : w ≫ rJ = rI ≫ t :=
    (InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ hφ F n).symm
  have hI : (nativeCocomplexComputation F I n).hom = uI.inv ≫ cI.hom ≫ aI.hom ≫ rI := rfl
  have hJ : (nativeCocomplexComputation F J n).hom = uJ.inv ≫ cJ.hom ≫ aJ.hom ≫ rJ := rfl
  have postcompose {A B B' C₀ D₀ : D}
      {x : A ⟶ B} {y : B ⟶ C₀} {x' : A ⟶ B'} {y' : B' ⟶ C₀}
      (h : x ≫ y = x' ≫ y') (z : C₀ ⟶ D₀) :
      x ≫ y ≫ z = x' ≫ y' ≫ z :=
    (Category.assoc x y z).symm.trans
      ((congrArg (fun k => k ≫ z) h).trans (Category.assoc x' y' z))
  calc
    _ = v ≫ uJ.inv ≫ cJ.hom ≫ aJ.hom ≫ rJ := congrArg (fun k => v ≫ k) hJ
    _ = uI.inv ≫ p ≫ cJ.hom ≫ aJ.hom ≫ rJ := postcompose hu' (cJ.hom ≫ aJ.hom ≫ rJ)
    _ = uI.inv ≫ cI.hom ≫ b ≫ aJ.hom ≫ rJ :=
      congrArg (fun k => uI.inv ≫ k) (postcompose hc (aJ.hom ≫ rJ))
    _ = uI.inv ≫ cI.hom ≫ aI.hom ≫ w ≫ rJ :=
      congrArg (fun k => uI.inv ≫ cI.hom ≫ k) (postcompose ha rJ)
    _ = uI.inv ≫ cI.hom ≫ aI.hom ≫ rI ≫ t :=
      congrArg (fun k => uI.inv ≫ cI.hom ≫ aI.hom ≫ k) hr
    _ = uI.inv ≫ cI.hom ≫ (aI.hom ≫ rI) ≫ t :=
      congrArg (fun k => uI.inv ≫ cI.hom ≫ k) (Category.assoc aI.hom rI t).symm
    _ = uI.inv ≫ (cI.hom ≫ aI.hom ≫ rI) ≫ t :=
      congrArg (fun k => uI.inv ≫ k) (Category.assoc cI.hom (aI.hom ≫ rI) t).symm
    _ = (uI.inv ≫ cI.hom ≫ aI.hom ≫ rI) ≫ t :=
      (Category.assoc uI.inv (cI.hom ≫ aI.hom ≫ rI) t).symm
    _ = _ := congrArg (fun k => k ≫ t) hI.symm

/-- The native hyperderived single object computes the ordinary right-derived object. -/
def nativeSingleComputation {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≅
      (F.rightDerived n).obj X :=
  (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).mapIso
      (F.rightDerivedFunctorPlus.mapIso (nativeSingleModelIso I)) ≪≫
    nativeCocomplexComputation F I n

/-- The actual native single-object computation preserves an original lifted object map. -/
theorem nativeSingleComputation_hom_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (n : ℤ)).map
        (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) ≫
        (nativeSingleComputation F J n).hom =
      (nativeSingleComputation F I n).hom ≫ (F.rightDerived n).map f := by
  let H := DerivedCategory.Plus.homologyFunctor D (n : ℤ)
  have h₁ := congrArg (fun v => H.map (F.rightDerivedFunctorPlus.map v))
    (nativeSingleModelIso_hom_naturality f I J φ hφ)
  simp only [Functor.map_comp] at h₁
  have h₂ := nativeCocomplexComputation_hom_naturality F f I J φ hφ n
  change _ ≫ (H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso J).hom) ≫
      (nativeCocomplexComputation F J n).hom) =
    (H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫
      (nativeCocomplexComputation F I n).hom) ≫ _
  calc
    _ = (H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫
        H.map (F.rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (nativeCocomplexPlusMap I J φ)))) ≫
        (nativeCocomplexComputation F J n).hom := by
      simpa only [Category.assoc] using congrArg
        (fun v => v ≫ (nativeCocomplexComputation F J n).hom) h₁
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun v => H.map (F.rightDerivedFunctorPlus.map (nativeSingleModelIso I).hom) ≫ v) h₂

end InjectiveResolution

end CategoryTheory
