/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryTestTensor

/-!
# Hom complexes of the frame diagram before changing coefficients

The frame augmentation and the original realization identify the lifted frame Hom complexes
with the geometric Hom complexes before applying inverse image.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open MathlibExt.AlgebraicGeometry.ProperOrdinaryModuleRealization
open scoped Simplicial

universe u v

section Lift

variable {k : Type u} [CommRing k]

/- Lifting to large scalars preserves quasi-isomorphisms. -/
theorem lift_quasiIso {X Y : Cochains k} (f : X ⟶ Y) (hf : QuasiIso f) :
    QuasiIso ((largeCochainLift k).map f) := by
  apply quasiIso_of_elements
  · intro n z hz w hw
    have hz' : (X.d (n + 1) (n + 1 + 1)).hom z.down = 0 := congrArg ULift.down hz
    have hw' : (Y.d n (n + 1)).hom w.down = (f.f (n + 1)).hom z.down := congrArg ULift.down hw
    obtain ⟨v, hv⟩ := elements_injective_of_quasiIso f hf n _ hz' _ hw'
    exact ⟨ULift.up v, congrArg ULift.up hv⟩
  · intro n w hw
    have hw' : (Y.d (n + 1) (n + 1 + 1)).hom w.down = 0 := congrArg ULift.down hw
    obtain ⟨z, v, hz, hv⟩ := elements_surjective_of_quasiIso f hf n _ hw'
    exact ⟨ULift.up z, ULift.up v, congrArg ULift.up hz, congrArg ULift.up hv⟩

private theorem compare {X Y X' Y' : Cochains k} (f : X ⟶ Y) (g : X' ⟶ Y')
    (hx : X = X') (hy : Y = Y') (h : ∀ (n : ℤ) (x : X.X n) (x' : X'.X n), HEq x x' →
      HEq ((f.f n).hom x) ((g.f n).hom x')) (hg : QuasiIso g) : QuasiIso f := by
  subst X' Y'
  have e : f = g := by ext n x; exact eq_of_heq (h n x x HEq.rfl)
  exact e.symm ▸ hg

private theorem compare_target {C : Type v} [DGCategory k C] {X : Cochains k}
    {L R L' R' : C} (f : X ⟶ dgHomComplex k L R) (g : X ⟶ dgHomComplex k L' R')
    (hl : L = L') (hr : R = R')
    (h : ∀ (n : ℤ) (x : X.X n), HEq ((f.f n).hom x) ((g.f n).hom x))
    (hg : QuasiIso g) : QuasiIso f := by
  subst L' R'
  exact compare f g rfl rfl (fun n x x' he => (eq_of_heq he) ▸ h n x) hg

end Lift

section Base

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (SB : ScalarLinearitySource B.ring (affineProperProjection D B)) (UL : CochainLiftModel B.ring)
    (T : SmallPerfectTestModel O L J C SB UL) (F : DGFrame B.ring (oppositeCategory T.category))
    (FB : NativeFramePerfectTests O L J C D B SB UL T F)

private abbrev aug (i : F.diagram.obj ⦋0⦌) : liftedDGCategory UL T.category :=
  ULift.up (((F.augmentation.app ⦋0⦌).obj i).unop)

/- The frame functor is a quasi-isomorphism on Hom complexes. -/
theorem frameHom_quasiIso (j i : F.diagram.obj ⦋0⦌) :
    QuasiIso (FB.functor.map (ULift.up (op i)) (ULift.up (op j))) := by
  let a := F.augmentation.app ⦋0⦌
  let f := (largeCochainLift B.ring).map (a.map j i)
  let r := aug O L J C D B SB UL T F
  let g := T.realization.map (r i) (r j)
  have h : QuasiIso f := by
    apply lift_quasiIso
    rw [quasiIso_iff]
    exact fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2
      ((EnrichedFunctor.IsQuasiEquivalence.isQuasiFullyFaithful
        (F.augmentation_weak ⦋0⦌)).isIso_homologyMap j i n)
  have h' : QuasiIso g := by
    rw [quasiIso_iff]
    exact fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2
      (T.quasiEquivalence.isQuasiFullyFaithful.isIso_homologyMap (r i) (r j) n)
  have hfg : QuasiIso (f ≫ g) := by infer_instance
  refine compare_target (C := geometricDG SB) (FB.functor.map _ _) (f ≫ g)
    (FB.object_eq i) (FB.object_eq j) ?_ hfg
  intro n z
  have e := FB.hom_eq j i n z.down
  rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply] at e
  exact e

attribute [local instance] HasDerivedCategory.standard

/- The frame objects are perfect. -/
theorem frameTest_perfect (i : F.diagram.obj ⦋0⦌) :
    IsSourcePerfect O L J C (DerivedCategory.Q.obj (FB.functor.obj (ULift.up (op i)))) := by
  rw [FB.object_eq]
  exact (T.realization.obj _).property.2

/- The frame objects are K-injective. -/
theorem frameTest_injective (i : F.diagram.obj ⦋0⦌) :
    CochainComplex.IsKInjective (FB.functor.obj (ULift.up (op i))) := by
  rw [FB.object_eq]
  exact (T.realization.obj _).property.1

end Base

section Transport

variable {k : Type u} [CommRing k] {A : Type v} [Category.{u} A] [Abelian A] [Linear k A]
    {X Y Z : CochainComplex A ℤ} {n : ℤ}

private theorem cancel_precompose (e : DGHom k 0 X Y) (he : dgDifferential k 0 e = 0)
    (hq : QuasiIso (closedCochainCone e he).1) [Z.IsKInjective] :
    Function.Injective (DGExt.compLeft (Z := Z) (DGExt.mk e he) (zero_add n)) := by
  rw [injective_iff_map_eq_zero]
  exact fun x hx => DGWeightedEvaluation.cancel_quasiIso e he hq x hx

private theorem comparison_precompose {B : Type*} [DGCategory k B]
    {F G : EnrichedFunctor (Cochains k) B (CochainComplex A ℤ)} (c : DGNatTrans F G)
    {x y : B} (e : DGHom k 0 (F.obj x) (G.obj x)) (he : e = c.dgApp x)
    (a : DGHom k n x y) (b : DGHom k 0 (G.obj y) (G.obj y)) :
    dgComp k e (dgComp k (G.dgMap n a) b (add_zero n)) (zero_add n) =
      dgComp k (dgComp k (F.dgMap n a) (c.dgApp y) (add_zero n)) b (add_zero n) := by
  rw [he, ← dgComp_assoc k _ _ _ (zero_add n) (add_zero n) (by omega),
    ← c.dgComp_dgMap_dgApp]

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

/- A sum represents the class of `g` if it does so after precomposition with `c`. -/
theorem rep_by_precomposition {B : Type*} [DGCategory k B]
    {F G : EnrichedFunctor (Cochains k) B (CochainComplex A ℤ)} (c : DGNatTrans F G)
    {x y : B} [hY : (G.obj y).IsKInjective]
    (h : QuasiIso (closedCochainCone (c.dgApp x) ((mem_dgCycles k).1
      (c.dgApp_mem_dgCycles x))).1) {l : ℕ} (a : Fin l → DGHom k n x y)
    (b : Fin l → DGHom k 0 (G.obj y) (G.obj y))
    (g : DGHom k n (G.obj x) (G.obj y)) (hg : dgDifferential k n g = 0)
    (hc : dgDifferential k n (∑ j, dgComp k (G.dgMap n (a j)) (b j) (add_zero n)) = 0)
    (hmap : ∃ h', DGExt.mk (∑ j, dgComp k
      (dgComp k (F.dgMap n (a j)) (c.dgApp y) (add_zero n)) (b j) (add_zero n)) h' =
      (DGExt.mk (c.dgApp x) ((mem_dgCycles k).1 (c.dgApp_mem_dgCycles x))).comp
        (DGExt.mk g hg) (zero_add n)) :
    DGExt.mk (∑ j, dgComp k (G.dgMap n (a j)) (b j) (add_zero n)) hc = DGExt.mk g hg := by
  obtain ⟨h', hh⟩ := hmap
  apply cancel_precompose (c.dgApp x) ((mem_dgCycles k).1 (c.dgApp_mem_dgCycles x)) h
  rw [DGExt.compLeft_apply, DGExt.compLeft_apply, ← hh, DGExt.mk_comp_mk]
  congr 1
  rw [dgComp_sum]
  exact Finset.sum_congr rfl fun i _ => comparison_precompose c _ rfl _ _

end Transport

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
