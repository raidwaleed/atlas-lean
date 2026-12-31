/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryTestGenerators
public import MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients

/-!
# Tensor cycles on ordinary tests

A finite sum in the frame Hom complex tensored with the coefficient algebra has a closed image
in the lifted envelope when the sum of the differentiated tensors is zero. Individual summands
need not be closed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.GeometricEnvelopeCoefficients (lift_dgComp coefficient_closed)
open scoped TensorProduct Simplicial

universe u

variable {k : Type u} [CommRing k]

section Tensor

variable {C D : DGCat k} (j i : C) (z : Dᵒᵖ)

private abbrev idx (C D : DGCat k) (i : C) (z : Dᵒᵖ) : enveloping C D :=
  (moduleIndex C D i z).unop

private def framePart (n : ℤ) : DGHom k n j i →ₗ[k] DGHom k n (idx C D i z) (idx C D j z) where
  toFun a := tensorArrow (C := C) (D := D) a (dgId k z) (add_zero n)
  map_add' a b := by simp only [tensorArrow, TensorProduct.add_tmul, map_add]
  map_smul' r a := by
    simp only [tensorArrow, ← TensorProduct.smul_tmul', map_smul, RingHom.id_apply]

private def scalarPart : DGHom k 0 z z →ₗ[k] DGHom k 0 (idx C D j z) (idx C D j z) where
  toFun b := tensorArrow (C := C) (D := D) (dgId k j) b (zero_add 0)
  map_add' a b := by simp only [tensorArrow, TensorProduct.tmul_add, map_add]
  map_smul' r a := by simp only [tensorArrow, TensorProduct.tmul_smul, map_smul, RingHom.id_apply]

private theorem d_framePart (n : ℤ) (a : DGHom k n j i) :
    dgDifferential k n (framePart j i z n a) = framePart j i z (n + 1) (dgDifferential k n a) := by
  have h := dgDifferential_dgTensorHom k (X := (op i, z.unop)) (Y := (op j, z.unop))
    (p := n) (q := 0) a (dgId k z.unop) (add_zero n)
  rw [dgDifferential_dgId, dgTensorHom_zero, smul_zero, add_zero] at h
  simp only [dgTensorHom_def] at h
  rcases z with ⟨z⟩
  simp only [framePart, LinearMap.coe_mk, AddHom.coe_mk, tensorArrow, dgId_op]
  exact h

private theorem d_scalarPart (b : DGHom k 0 z z) (hb : dgDifferential k 0 b = 0) :
    dgDifferential k 0 (scalarPart j z b) = 0 := by
  have h := dgDifferential_dgTensorHom k (X := (op j, z.unop)) (Y := (op j, z.unop))
    (p := 0) (q := 0) (dgId k (op j)) b (zero_add 0)
  have h' : dgDifferential k (X := z.unop) (Y := z.unop) 0 b = 0 := hb
  rw [dgDifferential_dgId, h', zero_dgTensorHom, dgTensorHom_zero, smul_zero, add_zero,
    dgTensorHom_def, dgId_op] at h
  exact h

variable {A : Type u} [AddCommGroup A] [Module k A] (s : A →ₗ[k] DGHom k 0 z z)

private def pairMap (n : ℤ) :
    DGHom k n j i →ₗ[k] A →ₗ[k] DGHom k n (idx C D i z) (idx C D j z) where
  toFun a :=
    { toFun := fun b => dgComp k (framePart j i z n a) (scalarPart j z (s b)) (add_zero n)
      map_add' _ _ := by rw [map_add, map_add, dgComp_add]
      map_smul' _ _ := by rw [map_smul, map_smul, dgComp_smul, RingHom.id_apply] }
  map_add' a b := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_dgComp]
  map_smul' a b := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_dgComp,
      RingHom.id_apply]

private theorem closed_of_tensor (hs : ∀ b, dgDifferential k 0 (s b) = 0) {n : ℤ} {l : ℕ}
    (a : Fin l → DGHom k n j i) (b : Fin l → A)
    (h : ∑ x, dgDifferential k n (a x) ⊗ₜ[k] b x = 0) :
    dgDifferential k n (∑ x, dgComp k (framePart j i z n (a x)) (scalarPart j z (s (b x)))
      (add_zero n)) = 0 := by
  rw [map_sum]
  simp only [dgDifferential_dgComp, d_framePart, d_scalarPart j z _ (hs _), dgComp_zero,
    smul_zero, add_zero]
  have e := congrArg (TensorProduct.lift (pairMap j i z s (n + 1))) h
  rw [map_sum, map_zero] at e
  exact e

end Tensor

section Lift

variable (UL : CochainLiftModel k) {W : DGCat k} {X Y Z : W}

private theorem closed_sum_up {l : ℕ} {p : ℤ} (a : Fin l → DGHom k p X Y)
    (b : Fin l → DGHom k 0 Y Z)
    (h : dgDifferential k p (∑ x, dgComp k (a x) (b x) (add_zero p)) = 0) :
    dgDifferential (LargeScalar k) p (∑ x, dgComp (LargeScalar k) (C := liftedDGCategory UL W)
      (X := ULift.up X) (Y := ULift.up Y) (Z := ULift.up Z) (p := p) (q := 0)
      (ULift.up (a x)) (ULift.up (b x)) (add_zero p)) = 0 := by
  simp only [lift_dgComp]
  let f : DGHom k p X Z →+ DGHom (LargeScalar k) (C := liftedDGCategory UL W) p
      (ULift.up X) (ULift.up Z) := AddMonoidHom.mk' (fun z => ULift.up z) (by intros; rfl)
  have hs := map_sum f (fun x => dgComp k (a x) (b x) (add_zero p)) Finset.univ
  rw [show (∑ x, (ULift.up (dgComp k (a x) (b x) (add_zero p)) : DGHom (LargeScalar k)
    (C := liftedDGCategory UL W) p (ULift.up X) (ULift.up Z))) = _ from hs.symm]
  exact congrArg ULift.up h

end Lift

section Frame

variable (UL : CochainLiftModel k) {T : DGCat k} (F : DGFrame k (oppositeCategory T))
    (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{u} k) (E : OrdinaryCoefficientSource N A)
    (j i : F.diagram.obj ⦋0⦌)

include E in
/- A vanishing sum of tensors gives a closed sum of composites of test generators. -/
theorem envelope_closed {n : ℤ} {l : ℕ} (a : Fin l → DGHom k n j i) (b : Fin l → A)
    (h : ∑ x, dgDifferential k n (a x) ⊗ₜ[k] b x = 0) :
    dgDifferential (LargeScalar k) n (∑ x, dgComp (LargeScalar k)
      (X := (envelopeTest UL F N A i).unop) (Y := (envelopeTest UL F N A j).unop)
      (Z := (envelopeTest UL F N A j).unop) (testGenerator UL F N A (a x))
      (scalarTestGenerator UL F N A E j (b x)) (add_zero n)) = 0 := by
  let D := coefficientCategory N (ordinaryAlgebras.obj A)
  let z : Dᵒᵖ := op PUnit.unit
  let s : A →ₗ[k] DGHom k 0 z z := E.degreeZero.symm.toLinearMap
  have hs (u : A) : dgDifferential k 0 (s u) = 0 :=
    coefficient_closed E (x := (PUnit.unit : D)) (y := (PUnit.unit : D)) (E.degreeZero.symm u)
  exact closed_sum_up UL (W := ordinaryEnvelope F N A) (fun x => framePart j i z n (a x))
    (fun x => scalarPart j z (s (b x))) (closed_of_tensor j i z s hs a b h)

end Frame

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
