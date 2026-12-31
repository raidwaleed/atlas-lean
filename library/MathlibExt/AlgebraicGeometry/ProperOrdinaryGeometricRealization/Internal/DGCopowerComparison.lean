/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCopowerMap
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGScalarFactor

/-!
# Transport of a scalar comparison

The map obtained by descending a linear family of cycles out of a copower is carried to the
corresponding descent by any linear functor preserving the legs. The comparison uses just the
values on the coefficient resolution and commutation with the degree-zero augmentation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open CochainComplex CochainComplex.HomComplex

universe u v w

variable {k : Type v} [CommRing k] {A : Type u} {B : Type w}
    [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B] [Linear k A] [Linear k B]
    (F : A ⥤ B) [F.Additive] [F.Linear k]
    {X Z Y : CochainComplex A ℤ} {P : Cochains k} {E : ModuleCat.{v} k}

/- The action of `F` on cochains, as a linear map. -/
def onHom (X Y : CochainComplex A ℤ) (p : ℤ) :
    DGHom k p X Y →ₗ[k] DGHom k p (applied F X) (applied F Y) where
  toFun f := (f : Cochain X Y p).map F
  map_add' a b := Cochain.map_add _ _ _
  map_smul' r a := by
    refine Cochain.ext _ _ fun i j e => ?_
    rw [Cochain.map_v, Cochain.smul_v, RingHom.id_apply, Cochain.smul_v, Cochain.map_v,
      Functor.map_smul]

private theorem onHom_d (p : ℤ) (a : DGHom k p X Y) :
    dgDifferential k p (onHom F X Y p a) = onHom F X Y (p + 1) (dgDifferential k p a) := by
  rw [dgDifferential_linearHomComplex, dgDifferential_linearHomComplex]
  exact δ_map p (p + 1) (a : Cochain X Y p) F

private def mappedHom (X Y : CochainComplex A ℤ) : dgHomComplex k X Y ⟶
    dgHomComplex k (applied F X) (applied F Y) where
  f p := ModuleCat.ofHom (onHom F X Y p)
  comm' p q h := by
    obtain rfl : q = p + 1 := h.symm
    ext x
    exact onHom_d F p x

private theorem onHom_post {p : ℤ} (a : DGHom k p X Z) (f : Z ⟶ Y) :
    onHom F X Y p (dgComp k a (Cochain.ofHom f : DGHom k 0 Z Y) (add_zero p)) =
      dgComp k (onHom F X Z p a)
        (Cochain.ofHom ((F.mapHomologicalComplex (.up ℤ)).map f) :
          DGHom k 0 (applied F Z) (applied F Y)) (add_zero p) := by
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero,
    one_smul, one_smul]
  exact (Cochain.map_comp Y a (Cochain.ofHom f) (add_zero p) F).trans
    (congrArg (fun g => (Cochain.map (a : Cochain X Z p) F).comp g (add_zero p))
      (Cochain.map_ofHom Z Y f F))

variable (L : Copower P X Z) (U : Copower P (applied F X) (applied F Z))
    (hl : ∀ p x, U.leg p x = onHom F X Z p (L.leg p x))
    (b : E →ₗ[k] DGHom k 0 X Y) (hb : ∀ x, dgDifferential k 0 (b x) = 0)

/- The functor `F` sends closed values of `b` to closed morphisms. -/
theorem onHom_closed (x : E) (h : dgDifferential k 0 (b x) = 0) :
    dgDifferential k 0 (((onHom F X Y 0).comp b) x) = 0 := by
  rw [LinearMap.comp_apply, onHom_d, h, map_zero]

private theorem fromScalars_map :
    Scalar.fromScalars b hb ≫ mappedHom F X Y = Scalar.fromScalars ((onHom F X Y 0).comp b)
      (fun x => onHom_closed F b x (hb x)) := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, Scalar.fromScalars, Scalar.fromScalars,
    HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.mkHomFromSingle_f, Category.assoc]
  rfl

include hl in
private theorem map_descMap (a : P ⟶ dgHomComplex k X Y) :
    (F.mapHomologicalComplex (.up ℤ)).map (L.descMap a) = U.descMap (a ≫ mappedHom F X Y) := by
  apply U.descMap_ext
  intro p x
  rw [hl, ← onHom_post, leg_descMap]
  rfl

include hl in
/- The functor `F` sends a map out of `L` given by scalars to the one given by their images. -/
theorem map_scalar_desc (a : P ⟶ Scalar.concentrated E) :
    (F.mapHomologicalComplex (.up ℤ)).map (L.descMap (a ≫ Scalar.fromScalars b hb)) =
      U.descMap (a ≫ Scalar.fromScalars ((onHom F X Y 0).comp b)
        (fun x => onHom_closed F b x (hb x))) := by
  rw [map_descMap F L U hl, Category.assoc, fromScalars_map]

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Copower
