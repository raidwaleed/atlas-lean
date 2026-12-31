/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryScalarTests
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGScalarFactor

/-!
# Small projective coefficient resolutions

Resolve the ordinary algebra first in its own universe, then transport the complexes and
maps along the ring equivalence with the lifted scalars. The lifted resolution still has
small terms and can be used to form a copower in a category with only small coproducts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
open HomologicalComplex CochainComplex

universe u v

variable {k : Type u} [CommRing k]

private theorem lift_projective (M : ModuleCat.{u} k) [Projective M] :
    Projective ((coefficientLift k).obj M) := by
  let e := (ULift.ringEquiv : LargeScalar k ≃+* k).symm
  have : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let g : M ≃ₛₗ[e.toRingHom] (coefficientLift k).obj M :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : Module.Projective (LargeScalar k) ((coefficientLift k).obj M) :=
    Module.Projective.of_equiv g
  exact ModuleCat.projective_of_categoryTheory_projective _

private theorem small_resolution (M : ModuleCat.{u} k) :
    ∃ (P : Cochains (LargeScalar k)) (a : P ⟶ Scalar.concentrated ((coefficientLift k).obj M)),
      QuasiIso a ∧ P.IsStrictlyLE 0 ∧ (∀ n, Projective (P.X n)) ∧ ∀ n, Small.{u} (P.X n) := by
  let R := projectiveResolution M
  let L := R.complex.extend ComplexShape.embeddingDownNat
  let e := extendSingleIso ComplexShape.embeddingDownNat M 0 (0 : ℤ) (by simp)
  let f : L ⟶ Scalar.concentrated M := extendMap R.π ComplexShape.embeddingDownNat ≫ e.hom
  have hq : QuasiIso f := by unfold f; infer_instance
  let P := (largeCochainLift k).obj L
  let g := (HomologicalComplex.singleMapHomologicalComplex (coefficientLift k) (.up ℤ) 0).app M
  let a : P ⟶ Scalar.concentrated ((coefficientLift k).obj M) := (largeCochainLift k).map f ≫ g.hom
  have h : QuasiIso ((largeCochainLift k).map f) := lift_quasiIso f hq
  refine ⟨P, a, ?_, ?_, ?_, fun n => small_ulift _⟩
  · unfold a
    infer_instance
  · rw [isStrictlyLE_iff]
    intro i hi
    have hle : CochainComplex.IsStrictlyLE L 0 := by unfold L; infer_instance
    exact (coefficientLift k).map_isZero ((isStrictlyLE_iff L 0).mp hle i hi)
  · intro i
    have : Projective (L.X i) := by unfold L; infer_instance
    exact lift_projective (L.X i)

variable {D : Type v} [Category.{u + 1} D] [Abelian D] [Linear (LargeScalar k) D]
    [HasColimitsOfSize.{u, u} D]

/- There is a small projective resolution of `A` with a copower of `X` by it. -/
theorem small_copower (A : CommAlgCat.{u} k) (X : CochainComplex D ℤ) :
    ∃ (P : Cochains (LargeScalar k)) (a : P ⟶ Scalar.concentrated (raised A))
      (Z : CochainComplex D ℤ), QuasiIso a ∧ P.IsStrictlyLE 0 ∧ (∀ n, Projective (P.X n)) ∧
      (∀ n, Small.{u} (P.X n)) ∧ Nonempty (Copower P X Z) := by
  obtain ⟨P, a, h, hle, hp, hs⟩ := small_resolution (ModuleCat.of k A)
  have : Small.{u} (LargeScalar k) := small_ulift _
  obtain ⟨Z, hZ⟩ := Copower.exists_of_small P hs X
  exact ⟨P, a, Z, h, hle, hp, hs, hZ⟩

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
