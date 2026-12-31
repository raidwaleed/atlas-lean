/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.WeightGeometry
public import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Singular cycles of weight zero

In each simplicial degree, the sections over a smooth scheme `U` of the presheaf of singular cycles
of weight zero are the free abelian group on the irreducible components of `U` (`rawIso`). So this
simplicial presheaf is constant in the simplicial direction (`singular_iso`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
open MotivicStandardSchemes EffectiveMotivicComplexModels NisnevichTransferModels
open scoped Simplicial

variable {k : Type} [Field k] {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G₀}
  (T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E) (C := C) (A := A) (R := R))

def group (U : SmoothScheme k) := ModuleCat.of ℤ
  (ULift.{1} (irreducibleComponents U.scheme.left →₀ ℤ))

def rawIso (n : SimplexCategoryᵒᵖ) (U : SmoothScheme k) :
    ((T.singular 0).object.obj n).obj.obj (op ⟨U⟩) ≅ group U := by
  let W := P.obj (A.simplex.obj n.unop) U
  let i := (⟨A.torus 0⟩ : CorrespondenceObject D₀ G₀)
  let b : irreducibleComponents W.scheme.left ≃ Generator W (A.torus 0) :=
    Equiv.ofBijective _ (basis_bijective A G₀ W)
  let e : Cycles W (A.torus 0) ≃ₗ[ℤ] (irreducibleComponents U.scheme.left →₀ ℤ) :=
    Finsupp.domLCongr (b.symm.trans (components A n.unop U))
  let h : ULift.{1} (Cycles W (A.torus 0)) ≃ₗ[ℤ] ULift.{1} (irreducibleComponents U.scheme.left →₀
      ℤ) :=
    ULift.moduleEquiv.trans (e.trans ULift.moduleEquiv.symm)
  exact ((T.singular 0).degreeIso n).app (op ⟨U⟩) ≪≫
    (T.reduced 0).object.obj.mapIso (eqToIso (C.objects_eq ⟨A.simplex.obj n.unop⟩ ⟨U⟩).symm).op ≪≫
    (T.reduced 0).iso.app (op ⟨W⟩) ≪≫
    ((IsAdditiveTransferPresheaf D₀ G₀).ι.mapIso (eqToIso (R.object_eq i).symm)).app (op ⟨W⟩) ≪≫
    (R.model i).valueIso ⟨W⟩ ≪≫ h.toModuleIso

private theorem split_iso {L M : ModuleCat.{1} ℤ} (U : SmoothScheme k)
    (i : L ≅ group U) (j : M ≅ group U) (f : L ⟶ M) (g : M ⟶ L) (h : f ≫ g = 𝟙 _) :
    IsIso f := by
  let _ : Finite (irreducibleComponents U.scheme.left) :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  let e : (group U) ≃ₗ[ℤ] (irreducibleComponents U.scheme.left →₀ ℤ) := ULift.moduleEquiv
  let _ : IsNoetherian ℤ (group U) := isNoetherian_of_injective e.toLinearMap e.injective
  let a := i.inv ≫ f ≫ j.hom
  let b := j.inv ≫ g ≫ i.hom
  have he : a ≫ b = 𝟙 _ := by simp [a, b, reassoc_of% h]
  have hb : Function.Surjective b := fun x => ⟨a x, ConcreteCategory.congr_hom he x⟩
  have hi : Function.Injective b := IsNoetherian.injective_of_surjective_of_injective
    (LinearMap.id (M := (group U)) (R := ℤ)) b.hom Function.injective_id hb
  have hm : Mono b := (ConcreteCategory.mono_of_injective b hi)
  have h' : b ≫ a = 𝟙 _ := (cancel_mono b).mp (by rw [Category.assoc, he, Category.comp_id,
    Category.id_comp])
  have : IsIso a := ⟨b, he, h'⟩
  have ha : f = i.hom ≫ a ≫ j.inv := by simp [a]
  rw [ha]
  infer_instance

def augment (n : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ n :=
  (SimplexCategory.isTerminalZero.from n.unop).op

theorem singular_iso (n : SimplexCategoryᵒᵖ) : IsIso ((T.singular 0).object.map (augment n)) := by
  let F := (T.singular 0).object
  let a := augment n
  let b : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  have h : F.map a ≫ F.map b = 𝟙 _ := by
    have hab : a ≫ b = 𝟙 _ := SimplexCategory.isTerminalZero.op.hom_ext _ _
    rw [← F.map_comp, hab, F.map_id]
  have hi (U : (CorrespondenceObject D₀ G₀)ᵒᵖ) : IsIso ((F.map a).hom.app U) := by
    exact split_iso U.unop.scheme (rawIso T _ _) (rawIso T _ _) _ ((F.map b).hom.app U)
      (congrArg (fun w => w.hom.app U) h)
  have : IsIso ((IsAdditiveTransferPresheaf D₀ G₀).ι.map (F.map a)) :=
    NatIso.isIso_of_isIso_app (F.map a).hom
  exact isIso_of_reflects_iso (F.map a) (IsAdditiveTransferPresheaf D₀ G₀).ι

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
