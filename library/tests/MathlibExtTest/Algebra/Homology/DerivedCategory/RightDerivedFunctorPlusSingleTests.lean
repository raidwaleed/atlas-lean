/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle

/-!
# Components of the comparisons with right derived functors on single objects

A file that imports `RightDerivedFunctorPlusSingle` in the ordinary way can compute the comparison
isomorphisms on an object. Each test but the last states one component as a composite of public
maps. The last one puts a further map after the comparison in degree zero.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor ComplexShape
open CategoryTheory.Functor.RightDerivedFunctorPlusSingle

universe v v' u u' w w'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [EnoughInjectives C] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- The `ℤ`-indexed right derived functor on an injective resolution: on an object, the comparison
is the composite of five maps. -/
example (n : ℤ) (X : C) :
    (rightDerivedPlusIsoRes F n).hom.app X =
      (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map ((singleIsoResPlusQh (C := C)).hom.app X)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map ((resDerivedIso F).inv.app X) ≫
        (plusHomologyIso (D := D) n).hom.app (F.mapHomotopyCategoryPlus.obj (resPlus.obj X)) ≫
        (HomotopyCategory.homologyFunctor D (up ℤ) n).map
          (F.mapHomotopyCategoryPlusCompι.hom.app (resPlus.obj X)) ≫
        (F.mapHomotopyCategory (up ℤ) ⋙ HomotopyCategory.homologyFunctor D (up ℤ) n).map
          ((resPlusCompιIso (C := C)).hom.app X) :=
  rfl

/-- The `ℕ`-indexed right derived functor on an injective resolution: on an object, the comparison
extends the resolution by zero and then compares `F` with that extension. -/
example (n : ℕ) (X : C) :
    (rightDerivedIsoRes F n).app X =
      ((HomotopyCategory.extendHomologyFunctorIso (C := D) embeddingUpNat n (n : ℤ) rfl).app
          ((F.mapHomotopyCategory (up ℕ)).obj
            ((HomotopyCategory.quotient C (up ℕ)).obj (injectiveResolution X).cocomplex))).symm ≪≫
        (HomotopyCategory.homologyFunctor D (up ℤ) (n : ℤ)).mapIso
          ((F.mapHomotopyCategoryExtendIso embeddingUpNat).app
            ((HomotopyCategory.quotient C (up ℕ)).obj (injectiveResolution X).cocomplex)) :=
  rfl

/-- The inverse of the comparison of the two indexings goes through the injective resolution. -/
example (n : ℕ) (X : C) :
    (RightDerivedFunctorPlusSingle.rightDerivedIso F n).inv.app X =
      (rightDerivedPlusIsoRes F n).hom.app X ≫ (rightDerivedIsoRes F n).inv.app X :=
  rfl

/-- The source of the unit on a single object, in any degree: the inverse of its identification
with `F` on an object. -/
example (n : ℤ) (X : C) :
    (RightDerivedFunctorPlusSingle.singleUnitSourceIso F n).inv.app X =
      (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := D) n).inv.app (F.obj X) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map ((mapSingleQhIso F n).inv.app X) := by
  simp only [RightDerivedFunctorPlusSingle.singleUnitSourceIso, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, whiskerRight_app,
    whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.rightUnitor_inv_app, Category.id_comp, Category.comp_id]

/-- The target of the unit on a single object, in any degree: its identification on an object. -/
example (n : ℤ) (X : C) :
    (RightDerivedFunctorPlusSingle.singleUnitTargetIso F n).hom.app X =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map ((singleQhIso (C := C) n).inv.app X)) := by
  simp only [RightDerivedFunctorPlusSingle.singleUnitTargetIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Iso.symm_hom, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id]

/-- In degree zero, the unit followed by the comparison and any further map is the canonical map
`F ⟶ R⁰F` followed by that map. The functor `F` is only assumed to be additive. -/
example {G : C ⥤ D} (h : F.rightDerived 0 ⟶ G) :
    F.rightDerivedFunctorPlusSingleUnit 0 ≫ (F.rightDerivedFunctorPlusSingleIso 0).hom ≫ h =
      F.toRightDerivedZero ≫ h :=
  F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_assoc h
