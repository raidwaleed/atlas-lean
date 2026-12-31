/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SliceInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import MathlibExt.AlgebraicGeometry.IntermediateExtension.Derived

/-!
# Transporting acyclicity in a commuting square

Suppose the global counit is invertible at a complex, and a second complex mapping to it by a
quasi-isomorphism has invertible local counit. When the restriction on the output is an exact
right adjoint with an exact left adjoint, the local counit is invertible at the first complex too.
The second complex need not compute the global derived functor.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.LocalAcyclicity

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension
open MathlibExt.AlgebraicGeometry.IntermediateExtension (derivedAdjunction)
open Functor

universe u v w

section Localization

variable {C D H K : Type*} [Category* C] [Category* D] [Category* H] [Category* K]
    {Q : C ⥤ D} (W : MorphismProperty C) [Q.IsLocalization W]
    (R : H ⥤ K) [R.IsRightAdjoint] {P : C ⥤ H} {L : D ⥤ H}
    (ε : Q ⋙ L ⟶ P) [L.IsLeftDerivedFunctor ε W]
    {M : D ⥤ K} (δ : Q ⋙ M ⟶ P ⋙ R)

include W in
private theorem transfer {X Y : C} (s : Y ⟶ X) [IsIso (Q.map s)] [IsIso (ε.app X)]
    [IsIso (δ.app Y)] : IsIso (δ.app X) := by
  let α : Q ⋙ (L ⋙ R) ⟶ P ⋙ R := (Functor.associator _ _ _).inv ≫ whiskerRight ε R
  let γ := (L ⋙ R).leftDerivedLift α W M δ
  have h (Z : C) : γ.app (Q.obj Z) ≫ α.app Z = δ.app Z :=
    (L ⋙ R).leftDerived_fac_app α W M δ Z
  have hX : IsIso (α.app X) := by
    dsimp [α]
    infer_instance
  have eq := γ.naturality (Q.map s)
  let b := (L ⋙ R).map (Q.map s)
  have hs : b ≫ α.app X = α.app Y ≫ (P ⋙ R).map s := α.naturality s
  have he : Epi (α.app Y) := by
    have : Epi (γ.app (Q.obj Y) ≫ α.app Y) := by rw [h]; infer_instance
    exact epi_of_epi (γ.app (Q.obj Y)) (α.app Y)
  have hm : Mono (α.app Y) := by
    have : Mono (α.app Y ≫ (P ⋙ R).map s) := by rw [← hs]; infer_instance
    exact mono_of_mono (α.app Y) ((P ⋙ R).map s)
  have hi : IsIso (α.app Y) := by
    refine ⟨inv (δ.app Y) ≫ γ.app (Q.obj Y), ?_, ?_⟩
    · rw [← cancel_mono (α.app Y), Category.assoc, Category.assoc, h,
        IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, h, IsIso.inv_hom_id]
  have hγ : IsIso (γ.app (Q.obj Y)) := by
    have t : γ.app (Q.obj Y) = δ.app Y ≫ inv (α.app Y) := by
      rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [t]
    infer_instance
  have hγ' : IsIso (γ.app (Q.obj X)) := by
    have t : γ.app (Q.obj X) = inv (M.map (Q.map s)) ≫ γ.app (Q.obj Y) ≫ b := by
      unfold b
      rw [← eq, IsIso.inv_hom_id_assoc]
    rw [t]
    infer_instance
  rw [← h]
  infer_instance

end Localization

attribute [local instance] HasDerivedCategory.standard

section Derived

variable {A : Type u} {B : Type w} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] (a : F ⊣ G)

include a in
/- The derived functor of the exact functor `G` is a right adjoint. -/
theorem derived_right [F.PreservesMonomorphisms] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] : G.mapDerivedCategory.IsRightAdjoint := by
  have := a.isLeftAdjoint
  have := F.preservesHomology_of_preservesMonos_and_cokernels
  have := F.preservesFiniteLimits_of_preservesHomology
  exact (derivedAdjunction a).isRightAdjoint

end Derived

section Comparison

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    (F : A ⥤ B) (G : C ⥤ D) (R : A ⥤ C) (S : B ⥤ D)
    [F.Additive] [G.Additive] [R.Additive] [S.Additive]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (e : R ⋙ G ≅ F ⋙ S)
    {LF : DerivedCategory A ⥤ DerivedCategory B}
    {LG : DerivedCategory C ⥤ DerivedCategory D}
    (ε : DerivedCategory.Q ⋙ LF ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (η : DerivedCategory.Q ⋙ LG ⟶ G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    [LF.IsLeftDerivedFunctor ε (HomologicalComplex.quasiIso A (.up ℤ))]

/- The functor on complexes given by `F`. -/
abbrev onComplex {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] := F.mapHomologicalComplex (.up ℤ)

/- Restriction followed by `LG`, computed on complexes. -/
def leftIso (LG : DerivedCategory C ⥤ DerivedCategory D) :
    DerivedCategory.Q ⋙ R.mapDerivedCategory ⋙ LG ≅ onComplex R ⋙ DerivedCategory.Q ⋙ LG :=
  (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight R.mapDerivedCategoryFactors LG ≪≫
    Functor.associator _ _ _

/- The two ways around the square of right adjoints agree on derived objects. -/
def rightIso : onComplex R ⋙ onComplex G ⋙ DerivedCategory.Q ≅
    (onComplex F ⋙ DerivedCategory.Q) ⋙ S.mapDerivedCategory :=
  (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ))
    DerivedCategory.Q ≪≫ Functor.associator (onComplex F) (onComplex S) DerivedCategory.Q ≪≫
    isoWhiskerLeft (onComplex F) S.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm

/- The comparison of `LG` with the functor `F`, after restriction. -/
def localComparison : DerivedCategory.Q ⋙ R.mapDerivedCategory ⋙ LG ⟶
    (onComplex F ⋙ DerivedCategory.Q) ⋙ S.mapDerivedCategory :=
  (leftIso R LG).hom ≫ whiskerLeft (onComplex R) η ≫ (rightIso F G R S e).hom

/- The comparison at `X` is an isomorphism iff `η` is one at the restriction of `X`. -/
theorem localComparison_iff (X : CochainComplex A ℤ) :
    IsIso ((localComparison F G R S e η).app X) ↔ IsIso (η.app ((onComplex R).obj X)) := by
  rw [localComparison, NatTrans.comp_app, NatTrans.comp_app, whiskerLeft_app,
    isIso_comp_left_iff, isIso_comp_right_iff]

include ε e in
/- If `η` is invertible at the restriction of `Y`, it is so at that of a quasi-isomorphic `X`. -/
theorem on_restriction [S.mapDerivedCategory.IsRightAdjoint] {X Y : CochainComplex A ℤ}
    (s : Y ⟶ X) [QuasiIso s] (h : IsIso (ε.app X))
    (hY : IsIso (η.app ((onComplex R).obj Y))) : IsIso (η.app ((onComplex R).obj X)) := by
  have := (localComparison_iff F G R S e η Y).2 hY
  exact (localComparison_iff F G R S e η X).1 (transfer (HomologicalComplex.quasiIso A (.up ℤ))
    S.mapDerivedCategory ε (localComparison F G R S e η) s)

end Comparison

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.LocalAcyclicity
