/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerived

/-!
# Composing unbounded right derived functors

Let the first of two additive functors carry K-injective cochain complexes to
K-injective cochain complexes. On a K-injective model, each of the three
derived units in the canonical comparison is invertible. If every source
complex admits such a model and the second functor is pointwise derivable,
the comparison is a natural isomorphism on the unbounded derived categories.
-/

public section

noncomputable section

open CategoryTheory

universe u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasDerivedCategory.{w₃} D]

variable (F : A ⥤ B) [F.Additive] (G : B ⥤ D) [G.Additive]

variable {RF : DerivedCategory A ⥤ DerivedCategory B}
  {RG : DerivedCategory B ⥤ DerivedCategory D}
  {RFG : DerivedCategory A ⥤ DerivedCategory D}
  (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
  (β : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RG)
  (γ : (F ⋙ G).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RFG)
  [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
  [RG.IsRightDerivedFunctor β (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))]
  [RFG.IsRightDerivedFunctor γ (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
  [(G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasPointwiseRightDerivedFunctor
    (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))]

/-- Suppose that every cochain complex in `A` has a quasi-isomorphism to a
K-injective complex and that the second functor has a pointwise right derived functor.
If the first functor sends K-injective complexes to K-injective complexes, the
canonical comparison for the two unbounded right derived functors is invertible. -/
theorem isIso_rightDerivedFunctorComp_of_preservesKInjective
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (a : K ⟶ I),
      I.IsKInjective ∧ QuasiIso a)
    (hF : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :
    IsIso (Functor.natTransOfIsRightDerivedFunctorComp
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ))
      DerivedCategory.Qh DerivedCategory.Qh DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) α β γ) := by
  let shape := ComplexShape.up ℤ
  let qA := DerivedCategory.Qh (C := A)
  let qB := DerivedCategory.Qh (C := B)
  let qD := DerivedCategory.Qh (C := D)
  let W := HomotopyCategory.quasiIso A shape
  let Fh := F.mapHomotopyCategory shape
  let Gh := G.mapHomotopyCategory shape
  let FGh := (F ⋙ G).mapHomotopyCategory shape
  let comparison := Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) shape
  let : (Fh ⋙ qB).HasPointwiseRightDerivedFunctor W :=
    Functor.hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions (Fh ⋙ qB) hA
  let : (FGh ⋙ qD).HasPointwiseRightDerivedFunctor W :=
    Functor.hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions (FGh ⋙ qD) hA
  let δ := Functor.natTransOfIsRightDerivedFunctorComp comparison qA qB qD W α β γ
  change IsIso δ
  refine (NatTrans.isIso_iff_isIso_app δ).2 fun X => ?_
  let q := DerivedCategory.Q (C := A)
  obtain ⟨I, a, hI, ha⟩ := hA (q.objPreimage X)
  let : I.IsKInjective := hI
  let Y := (HomotopyCategory.quotient A shape).obj I
  let : IsIso (q.map a) := (DerivedCategory.isIso_Q_map_iff_quasiIso A a).2 ha
  let e : qA.obj Y ≅ X :=
    (DerivedCategory.quotientCompQhIso A).app I ≪≫
      (asIso (q.map a)).symm ≪≫ q.objObjPreimageIso X
  have hγ : IsIso (γ.app Y) :=
    Functor.isIso_rightDerivedUnit_app_of_isKInjective (FGh ⋙ qD) qA RFG γ I
  have hα : IsIso (α.app Y) :=
    Functor.isIso_rightDerivedUnit_app_of_isKInjective (Fh ⋙ qB) qA RF α I
  let FI : CochainComplex B ℤ := (F.mapHomologicalComplex shape).obj I
  letI : CochainComplex.IsKInjective FI := hF I hI
  have hβ : IsIso (β.app (Fh.obj Y)) := by
    change IsIso (β.app ((HomotopyCategory.quotient B shape).obj FI))
    exact Functor.isIso_rightDerivedUnit_app_of_isKInjective (Gh ⋙ qD) qB RG β FI
  exact (NatTrans.isIso_app_iff_of_iso δ e).1
    (Functor.isIso_natTransOfIsRightDerivedFunctorComp_app comparison qA qB qD W α β γ Y hγ hα hβ)

/-- The natural isomorphism given by the canonical unbounded right derived comparison. -/
def rightDerivedFunctorCompIsoOfPreservesKInjective
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (a : K ⟶ I),
      I.IsKInjective ∧ QuasiIso a)
    (hF : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :
    RFG ≅ RF ⋙ RG := by
  let δ := Functor.natTransOfIsRightDerivedFunctorComp
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ))
    DerivedCategory.Qh DerivedCategory.Qh DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) α β γ
  let : IsIso δ := isIso_rightDerivedFunctorComp_of_preservesKInjective F G α β γ hA hF
  exact asIso δ

/-- The hom of the comparison isomorphism is the map determined by the three derived units. -/
@[simp]
theorem rightDerivedFunctorCompIsoOfPreservesKInjective_hom
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (a : K ⟶ I),
      I.IsKInjective ∧ QuasiIso a)
    (hF : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :
    (rightDerivedFunctorCompIsoOfPreservesKInjective F G α β γ hA hF).hom =
      Functor.natTransOfIsRightDerivedFunctorComp
        (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ))
        DerivedCategory.Qh DerivedCategory.Qh DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) α β γ := by
  unfold rightDerivedFunctorCompIsoOfPreservesKInjective
  rfl

end CategoryTheory.Functor
