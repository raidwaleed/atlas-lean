/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.WeightZChains
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashSection

/-!
# Cohomology of degree and weight zero

The cohomology of degree zero and weight zero of a smooth scheme `X` with coefficients in `D` is the
group of sections over `X` of a sheaf: the term in degree zero of the coefficient complex of weight
zero, tensored with `D` (`compute`).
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
open MotivicCohomologyProducts MotivicCycleProducts MotivicTensorOperations MotivicTorusClassModels
open MotivicAffineQuotientModels GeneralMotivicBundleThom MathlibExt.SpectraSource
open scoped Simplicial ZeroObject

attribute [local instance] HasDerivedCategory.standard

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (F : ReducedFreeNisSystem k) (Q : PointedSimplicialModuleFunctor k)
  (J : ReducedFreeAdjunction F Q) (Msec : ModuleSectionSystem Q)
  (X : SmoothScheme k) (Y : NisModules (k := k))

def evalFree : (freeTerm F X ⟶ Y) →+ Y.obj.obj (op X) :=
  AddMonoidHom.mk' (fun a => a.hom.app (op X)
    (reducedGenerator F (representedPointed X) (op ⦋0⦌) (op X) PUnit.unit
      (representedSection X (op ⦋0⦌) (op X) (𝟙 X)))) (by intros; rfl)

include J Msec in
theorem evalFree_surjective : Function.Surjective (evalFree F X Y) := by
  intro y
  let L := (Functor.const SimplexCategoryᵒᵖ).obj Y
  let a := (J.adjunction.homEquiv (representedPointed X) L).symm (Msec.sectionMap Y X y)
  refine ⟨a.app (op ⦋0⦌), ?_⟩
  have h := adjoint_generator F Q J a (op ⦋0⦌) (op X) PUnit.unit
    (representedSection X (op ⦋0⦌) (op X) (𝟙 X))
  have he : J.adjunction.homEquiv _ L a = Msec.sectionMap Y X y :=
    (J.adjunction.homEquiv _ L).apply_symm_apply _
  rw [he] at h
  have hy := Msec.value Y X y X (𝟙 X) (op ⦋0⦌)
  rw [op_id, CategoryTheory.Functor.map_id] at hy
  change (((Q.underlyingIso.app L).hom.app (op X)).app (op ⦋0⦌))
    ((((Msec.sectionMap Y X y).right.app (op X)).app (op ⦋0⦌))
      (representedSection X (op ⦋0⦌) (op X) (𝟙 X))) = y at hy
  erw [h] at hy
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (Q.underlyingIso.app L).inv_hom_id (op X)) (op ⦋0⦌))
    _).symm.trans hy

theorem evalFree_injective : Function.Injective (evalFree F X Y) := by
  intro a b h
  let L := (F.functor.obj (representedPointed X)).obj (op ⦋0⦌)
  let adj := sheafificationAdjunction (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)
  let f := adj.homEquiv L Y a
  let g := adj.homEquiv L Y b
  apply (adj.homEquiv L Y).injective
  change f = g
  let i := fun U => F.valueIso (representedPointed X) (op ⦋0⦌) U PUnit.unit
  let gen := (i (op X)).inv (ReducedFreeModule.mk ℤ
    (representedSection X (op ⦋0⦌) (op X) (𝟙 X)))
  have hid : f.app (op X) gen = g.app (op X) gen := h
  apply NatTrans.ext
  funext U
  apply (cancel_epi (i U).inv).mp
  ext v
  change Option (ULift.{1} (U.unop ⟶ X)) at v
  cases v with
  | none =>
    have hx : ReducedFreeModule.mk ℤ (none : Option (ULift.{1} (U.unop ⟶ X))) =
        (0 : ReducedFreeModule ℤ (none : Option (ULift.{1} (U.unop ⟶ X)))) :=
      ReducedFreeModule.mk_self ℤ
    rw [hx, map_zero, map_zero]
  | some v =>
    have hv : L.map v.down.op gen = (i U).inv (ReducedFreeModule.mk ℤ (some v)) := by
      apply (ConcreteCategory.bijective_of_isIso (i U).hom).1
      refine (F.restriction_eq (representedPointed X) (op ⦋0⦌) (op X) U v.down.op
        PUnit.unit PUnit.unit rfl (representedSection X (op ⦋0⦌) (op X) (𝟙 X))).trans ?_
      change ReducedFreeModule.mk ℤ (some (ULift.up (v.down ≫ 𝟙 X))) = _
      rw [Category.comp_id]
      exact (ConcreteCategory.congr_hom (i U).inv_hom_id _).symm
    change f.app U ((i U).inv (ReducedFreeModule.mk ℤ (some v))) =
      g.app U ((i U).inv (ReducedFreeModule.mk ℤ (some v)))
    rw [← hv]
    exact (ConcreteCategory.congr_hom (f.naturality v.down.op) gen).trans
      ((congrArg (fun w => Y.obj.map v.down.op w) hid).trans
        (ConcreteCategory.congr_hom (g.naturality v.down.op) gen).symm)

variable {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G₀} {S : TransferSheafificationModel D₀ G₀}
  {T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E) (C := C) (A := A) (R := R)}
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (B : CoefficientComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)

/- Derived weight-zero cohomology of a represented space is just sections of
the zeroth term of the simplicial sheaf after tensoring with the coefficient. -/
def compute (J : ReducedFreeAdjunction F Q) (Msec : ModuleSectionSystem Q) (D : ModuleCat.{1} ℤ) :
    ReducedCohomology B F (representedPointed X) 0 0 D ≃+
      (term₀ (S := S) (T := T) N D).obj.obj (op X) := by
  let L := term₀ (S := S) (T := T) N D
  let A₀ := freeTerm F X
  let s := DerivedCategory.singleFunctor (NisModules (k := k)) 0
  let h : s.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful _
  let e := freeDerived F X
  let g := (shiftFunctorZero _ ℤ).app (DerivedCategory.Q.obj ((B.weightFunctor 0).obj D)) ≪≫
    coefficientDerived N B D
  let φ : (A₀ ⟶ L) ≃ ReducedCohomology B F (representedPointed X) 0 0 D :=
    h.homEquiv.trans (Iso.homCongr e.symm g.symm)
  have ha (a b : A₀ ⟶ L) : φ (a+b) = φ a + φ b := by
    change e.hom ≫ s.map (a+b) ≫ g.inv = (e.hom ≫ s.map a ≫ g.inv) + (e.hom ≫ s.map b ≫ g.inv)
    rw [s.map_add, Preadditive.add_comp, Preadditive.comp_add]
  let ψ : (A₀ ⟶ L) ≃+ ReducedCohomology B F (representedPointed X) 0 0 D :=
    { φ with map_add' := ha }
  exact ψ.symm.trans (AddEquiv.ofBijective (evalFree F X L)
    ⟨evalFree_injective F X L, evalFree_surjective F Q J Msec X L⟩)

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
