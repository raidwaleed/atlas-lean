/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.WeightZeroPoint

/-!
# Weight-zero cohomology of an irreducible scheme

In degree zero and weight zero, the integral motivic cohomology of an irreducible smooth scheme is
`ℤ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
open MotivicStandardSchemes EffectiveMotivicComplexModels NisnevichTransferModels
open PointedMotivicModels ReducedMotivicCohomologyModels MotivicRealizationComparisons
open MotivicCycleProducts MotivicTorusClassModels MotivicAffineQuotientModels
open scoped Simplicial TensorProduct

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (G₀ : GraphSystem k)

/- Sections of a sheafification over an irreducible scheme, for a presheaf constant on
irreducible schemes. -/
def sheafSections {L : (SmoothScheme k)ᵒᵖ ⥤ ModuleCat.{1} ℤ} (hL : ConstantOnIrreducibles L)
    (X : SmoothScheme k) (hX : IrreducibleSpace X.scheme.left) :
    L.obj (op X) ≃ₗ[ℤ] (sheafify (nisnevichTopology (k := k)) L).obj (op X) :=
  LinearEquiv.ofBijective ((unitAt L).app (op X)).hom (unit_bijective G₀ hL X hX)

include G₀ in
theorem constantCoefficient_constant (V : ModuleCat.{1} ℤ) :
    ConstantOnIrreducibles (constantCoefficient (k := k) V).obj :=
  (constantOnIrreducibles_const V).sheafify G₀

/- The sections of a constant sheaf over an irreducible scheme. -/
def constantSections (V : ModuleCat.{1} ℤ) (X : SmoothScheme k)
    (hX : IrreducibleSpace X.scheme.left) :
        V ≃ₗ[ℤ] (constantCoefficient (k := k) V).obj.obj (op X) :=
  sheafSections G₀ (constantOnIrreducibles_const V) X hX

variable (N : NisTensorSystem k)

/- The value of the tensor presheaf, as an additive group. -/
def tensorValue (F H : NisModules (k := k)) (U : (SmoothScheme k)ᵒᵖ) :
    (N.presheaf F H).obj U ≃+ (F.obj.obj U ⊗[ℤ] H.obj.obj U) :=
  (N.termIso F H U).toLinearEquiv.toAddEquiv

/- The tensor presheaf of two sheaves constant on irreducible schemes has the same property. -/
theorem tensor_constant {F H : NisModules (k := k)} (hF : ConstantOnIrreducibles F.obj)
    (hH : ConstantOnIrreducibles H.obj) : ConstantOnIrreducibles (N.presheaf F H) := by
  intro Y X hY hX f
  let a : F.obj.obj (op X) ≃ₗ[ℤ] F.obj.obj (op Y) :=
    LinearEquiv.ofBijective (F.obj.map f.op).hom (hF Y X hY hX f)
  let b : H.obj.obj (op X) ≃ₗ[ℤ] H.obj.obj (op Y) :=
    LinearEquiv.ofBijective (H.obj.map f.op).hom (hH Y X hY hX f)
  let i := tensorValue N F H (op X)
  let j := tensorValue N F H (op Y)
  have hh (w : F.obj.obj (op X) ⊗[ℤ] H.obj.obj (op X)) :
      j ((N.presheaf F H).map f.op (i.symm w)) = TensorProduct.congr a b w := by
    induction w using TensorProduct.inductionOn with
    | tmul x y => exact N.presheaf_action F H (op X) (op Y) f.op x y
    | add x y hx hy => simp only [map_add, hx, hy]
  have h : ⇑((N.presheaf F H).map f.op) = j.symm ∘ TensorProduct.congr a b ∘ i := by
    funext z
    apply j.injective
    simpa using hh (i z)
  rw [h]
  exact j.symm.bijective.comp ((TensorProduct.congr a b).bijective.comp i.bijective)

variable {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G₀} {S : TransferSheafificationModel D₀ G₀}
  {T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E) (C := C) (A := A) (R := R)}

/- The weight-zero singular sheaf in simplicial degree zero. -/
abbrev sheafZero : NisModules (k := k) :=
  (singularNis (D := D₀) (G := G₀) (P := P) (E := E) (C := C) (A := A) (R := R) (S := S) T 0).obj
    (op ⦋0⦌)

/- It is the ordinary sheafification of the raw presheaf. -/
def sheafZeroIso : (sheafZero (S := S) (T := T)).obj ≅
    sheafify (nisnevichTopology (k := k)) (rawZero T) :=
  (sheafToPresheaf _ _).mapIso (S.underlyingIso.app ((T.singular 0).object.obj (op ⦋0⦌)))

theorem sheafZero_constant : ConstantOnIrreducibles (sheafZero (S := S) (T := T)).obj :=
  ((rawZero_constant T).sheafify G₀).of_iso (sheafZeroIso (S := S) (T := T)).symm

/- Its sections over an irreducible scheme are the integers. -/
def sheafZeroSections (X : SmoothScheme k) (hX : IrreducibleSpace X.scheme.left) :
    ℤ ≃ₗ[ℤ] (sheafZero (S := S) (T := T)).obj.obj (op X) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ (rawPoint T X)) (by
    have h : ⇑(LinearMap.toSpanSingleton ℤ _ (rawPoint T X)) = fun n : ℤ => n • rawPoint T X :=
      funext fun n => Int.cast_smul_eq_zsmul ℤ n (rawPoint T X)
    rw [h]
    exact rawPoint_bijective T X hX)).trans
    ((sheafSections G₀ (rawZero_constant T) X hX).trans
      ((sheafZeroIso (S := S) (T := T)).symm.app (op X)).toLinearEquiv)

variable (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (B : CoefficientComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)
  (F : ReducedFreeNisSystem k) (Q : PointedSimplicialModuleFunctor k)

attribute [-instance] AddCommGroup.toIntModule in
omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
/- Cancel an integral tensor factor. -/
def unitTensor {M L V : ModuleCat.{1} ℤ} (a : ℤ ≃ₗ[ℤ] M) (b : V ≃ₗ[ℤ] L) : (M ⊗[ℤ] L) ≃+ V :=
  ((TensorProduct.congr a b).symm.trans (TensorProduct.lid ℤ V)).toAddEquiv

/- Degree zero, weight zero cohomology of an irreducible scheme is the coefficient group. -/
def weightZeroEquiv (J : ReducedFreeAdjunction F Q) (Msec : ModuleSectionSystem Q)
    (V : ModuleCat.{1} ℤ) (X : SmoothScheme k) (hX : IrreducibleSpace X.scheme.left) :
    ReducedCohomology B F (representedPointed X) 0 0 V ≃+ V := by
  let H := sheafZero (S := S) (T := T)
  let e₁ : (term₀ (S := S) (T := T) N V).obj.obj (op X) ≃ₗ[ℤ]
      (sheafify (nisnevichTopology (k := k)) (N.presheaf H (constantCoefficient V))).obj (op X) :=
    (((sheafToPresheaf _ _).mapIso (N.objectIso H (constantCoefficient V))).app
      (op X)).toLinearEquiv
  let e₂ := sheafSections G₀ (tensor_constant N (sheafZero_constant (S := S) (T := T))
    (constantCoefficient_constant G₀ V)) X hX
  let e₄ : (H.obj.obj (op X) ⊗[ℤ] (constantCoefficient (k := k) V).obj.obj (op X)) ≃+ V :=
    unitTensor (sheafZeroSections (S := S) (T := T) X hX) (constantSections G₀ V X hX)
  exact (compute F Q X N B J Msec V).trans
    (e₁.toAddEquiv.trans (e₂.symm.toAddEquiv.trans
    ((tensorValue N H (constantCoefficient V) (op X)).trans e₄)))

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
