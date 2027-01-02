/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryTestBase
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGDerivedClosure
public import MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients

/-!
# Reaching a geometric test from the zero frame

The frame augmentation gives an isomorphism in the opposite homotopy category. Passing to
the coefficient lift reverses it back, and the given realization then supplies the geometric
representative. Only a retract is needed for testing membership in a thick subcategory.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.DGSource MathlibExt.DGSource.DGHomotopyCategory
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients (lift_dgComp lift_dgId)
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open scoped Simplicial

universe u v
attribute [local instance] HasDerivedCategory.standard

section Representatives

variable {k : Type u} [CommRing k] {D : Type v} [DGCategory k D] {X Y : D}

private theorem represent_retract (r : Retract (of k X) (of k Y)) :
    ∃ (a : DGHom k 0 X Y) (b : DGHom k 0 Y X), a ∈ dgCycles k X Y ∧ b ∈ dgCycles k Y X ∧
      ∃ c : DGHom k (-1) X X, dgDifferential k (-1) c = dgComp k a b (add_zero 0) - dgId k X := by
  obtain ⟨a, ha, h₁⟩ := exists_homOf_eq k r.i
  obtain ⟨b, hb, h₂⟩ := exists_homOf_eq k r.r
  have h := r.retract
  rw [← h₁, ← h₂, homOf_comp, ← homOf_dgId, homOf_eq_iff, mem_dgBoundaries, dgCompZero_def] at h
  exact ⟨a, b, ha, hb, h⟩

private theorem realize_retract {A : Type v} [Category.{u} A] [Abelian A] [Linear k A]
    {K L : CochainComplex A ℤ} (r : Retract (of k K) (of k L)) :
    Nonempty (Retract (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)) := by
  obtain ⟨a, b, ha, hb, c, hc⟩ := represent_retract r
  refine derived_retract (DGExt.mk a ((mem_dgCycles _).mp ha))
    (DGExt.mk b ((mem_dgCycles _).mp hb)) ?_
  rw [DGExt.mk_comp_mk, DGExt.id, DGExt.mk_eq_mk_iff, mem_boundaries (m := -1) (by omega)]
  exact ⟨c, hc⟩

end Representatives

section Lift

variable {k : Type u} [CommRing k] (UL : CochainLiftModel k) {W : DGCat k} {X Y : W}

private theorem op_retract (r : Retract (of k (op Y)) (of k (op X))) :
    Nonempty (Retract (of (LargeScalar k) (C := liftedDGCategory UL W) (ULift.up Y))
      (of (LargeScalar k) (C := liftedDGCategory UL W) (ULift.up X))) := by
  obtain ⟨a, b, ha, hb, c, hc⟩ := represent_retract r
  erw [dgComp_op k (X := Y) (Y := X) (Z := Y) (p := 0) (q := 0) a b (add_zero 0),
    dgId_op k Y, zero_mul, Int.negOnePow_zero, one_smul] at hc
  let i : DGHom (LargeScalar k) (C := liftedDGCategory UL W) 0 (ULift.up Y) (ULift.up X) :=
    ULift.up b
  let p : DGHom (LargeScalar k) (C := liftedDGCategory UL W) 0 (ULift.up X) (ULift.up Y) :=
    ULift.up a
  have hb' := (mem_dgCycles k).mp hb
  have ha' := (mem_dgCycles k).mp ha
  have hi : i ∈ dgCycles (LargeScalar k) _ _ := (mem_dgCycles _).mpr (congrArg ULift.up hb')
  have hp : p ∈ dgCycles (LargeScalar k) _ _ := (mem_dgCycles _).mpr (congrArg ULift.up ha')
  refine ⟨⟨homOf _ i hi, homOf _ p hp, ?_⟩⟩
  rw [homOf_comp, ← homOf_dgId, homOf_eq_iff, mem_dgBoundaries]
  refine ⟨ULift.up c, ?_⟩
  rw [dgCompZero_def, lift_dgId]
  unfold i p
  rw [lift_dgComp UL (C := W) (x := Y) (y := X) (z := Y) (p := 0) (q := 0) b a]
  exact congrArg ULift.up hc

end Lift

section Frame

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (SB : ScalarLinearitySource B.ring (affineProperProjection D B)) (UL : CochainLiftModel B.ring)
    (T : SmallPerfectTestModel O L J C SB UL) (F : DGFrame B.ring (oppositeCategory T.category))
    (FB : NativeFramePerfectTests O L J C D B SB UL T F)

private def original : EnrichedFunctor (Cochains (LargeScalar B.ring))
    (perfectDGCategory O L J C SB) (geometricDG SB) where
  obj X := X.obj
  map _ _ := 𝟙 _
  map_id _ := by rfl
  map_comp _ _ _ := by
    simp only [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    rfl

/- Each perfect object is a retract of a frame object in the derived category. -/
theorem frame_retract (E : perfectDGCategory O L J C SB) :
    ∃ i : F.diagram.obj ⦋0⦌, Nonempty (Retract (DerivedCategory.Q.obj E.obj)
      (DerivedCategory.Q.obj (FB.functor.obj (ULift.up (op i))))) := by
  let := SB.linear
  obtain ⟨Y, ⟨e⟩⟩ := T.quasiEquivalence.essentiallySurjective E
  obtain ⟨i, ⟨f⟩⟩ := EnrichedFunctor.IsQuasiEquivalence.essentiallySurjective
    (F.augmentation_weak ⦋0⦌) (op Y.down)
  obtain ⟨r⟩ := op_retract UL (W := T.category) (Y := Y.down)
    (X := ((F.augmentation.app ⦋0⦌).obj i).unop) (Retract.ofIso f.symm)
  let p := (Retract.ofIso e.symm).trans (r.map T.realization.mapDGHomotopyCategory)
  refine ⟨i, ?_⟩
  rw [FB.object_eq]
  exact realize_retract (k := LargeScalar B.ring) (A := Modules (familySpace D B.test))
    (p.map (original O L J C D B SB).mapDGHomotopyCategory)

end Frame

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
