/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGTestLocalizing
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DerivedSum

/-!
# Derived closure under DG cones and shifts

The decompositions of two strict cones on the same map give mutually inverse closed maps.
In degree zero the inverse relations on cohomology classes already induce inverse derived
maps. Thus a triangulated property of complexes can be used with DG cones and shifts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open CochainComplex CochainComplex.HomComplex

universe v u t
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k]

section Cones

variable {C : Type*} [DGCategory k C] {X Y Z W : C} {f : DGHom k 0 X Y}
    (K : DGCone f Z) (L : DGCone f W)

private def transferCone : DGHom k 0 Z W :=
  dgComp k K.p L.j (by omega) + dgComp k K.q L.i (add_zero 0)

private theorem transfer_closed : dgDifferential k 0 (transferCone K L) = 0 := by
  have h : dgDifferential k (-1) L.j = dgComp k f L.i (add_zero 0) := L.d_j
  rw [transferCone, map_add, dgDifferential_dgComp, dgDifferential_dgComp,
    K.d_p, zero_dgComp, h, K.d_q, L.d_i, dgComp_zero, smul_zero,
    dgComp_assoc k K.p f L.i (add_zero 1) (add_zero 0) (by omega),
    Int.negOnePow_one, Units.neg_smul, one_smul]
  exact (congrArg₂ (· + ·) (zero_add _) (add_zero _)).trans (neg_add_cancel _)

private theorem transfer_source : dgComp k K.j (transferCone K L) (add_zero (-1)) = L.j := by
  rw [transferCone, dgComp_add,
    ← dgComp_assoc k K.j K.p L.j (show -1 + 1 = (0 : ℤ) by omega) (by omega) (by omega),
    K.j_p, dgId_dgComp,
    ← dgComp_assoc k K.j K.q L.i (add_zero _) (add_zero 0) (by omega),
    K.j_q, zero_dgComp, add_zero]

private theorem transfer_target : dgComp k K.i (transferCone K L) (add_zero 0) = L.i := by
  rw [transferCone, dgComp_add,
    ← dgComp_assoc k K.i K.p L.j (zero_add 1) (by omega) (by omega), K.i_p, zero_dgComp,
    ← dgComp_assoc k K.i K.q L.i (add_zero 0) (add_zero 0) (by omega), K.i_q,
    dgId_dgComp, zero_add]

private theorem transfer_inverse : dgComp k (transferCone K L) (transferCone L K) (add_zero 0) =
    dgId k Z := by
  unfold transferCone
  rw [add_dgComp,
    dgComp_assoc k K.p L.j _ (show 1 + (-1) = (0 : ℤ) by omega) (add_zero _) (by omega),
    dgComp_assoc k K.q L.i _ (add_zero 0) (add_zero 0) (by omega)]
  change dgComp k K.p (dgComp k L.j (transferCone L K) _) _ +
    dgComp k K.q (dgComp k L.i (transferCone L K) _) _ = _
  rw [transfer_source, transfer_target, K.sum]

end Cones

variable {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {X Y Z : CochainComplex A ℤ}

/- Every class of degree `0` is the class of a chain map. -/
theorem class_rep (x : DGExt k 0 X Y) : ∃ f : X ⟶ Y, homClass k f = x := by
  obtain ⟨a, ha, rfl⟩ := x.exists_rep
  refine ⟨(cocycle a ha).homOf, ?_⟩
  rw [homClass]
  congr 1
  exact Cocycle.cochain_ofHom_homOf_eq_coe (cocycle a ha)

private theorem Q_eq_of_class {f g : X ⟶ Y} (h : homClass k f = homClass k g) :
    DerivedCategory.Q.map f = DerivedCategory.Q.map g := by
  rw [homClass, homClass, DGExt.mk_eq_mk_iff, mem_boundaries (m := -1) (by omega)] at h
  obtain ⟨w, hw⟩ := h
  apply DerivedCategory.Q_map_eq_of_homotopy A
  refine (Cochain.equivHomotopy _ _).symm ⟨w, ?_⟩
  exact (sub_eq_iff_eq_add.mp ((CochainComplex.linearHomComplex_d_hom_apply k X Y _ _
    w).symm.trans hw).symm)

/- Classes composing to the identity make `X` a retract of `Y` in the derived category. -/
theorem derived_retract (x : DGExt k 0 X Y) (y : DGExt k 0 Y X)
    (h : x.comp y (add_zero 0) = DGExt.id k X) :
    Nonempty (Retract (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj Y)) := by
  obtain ⟨f, rfl⟩ := class_rep x
  obtain ⟨g, rfl⟩ := class_rep y
  rw [← homClass_comp, ← homClass_id] at h
  exact ⟨⟨DerivedCategory.Q.map f, DerivedCategory.Q.map g,
    by rw [← Functor.map_comp, Q_eq_of_class h, DerivedCategory.Q.map_id]⟩⟩

section Property

variable (P : ObjectProperty (DerivedCategory A)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]

/- If `X` lies in `P` in the derived category, so does any of its shifts `Y`. -/
theorem prop_shift {n m : ℤ} {e : n + m = 0} (S : DGShift (R := k) X Y n m e)
    (h : P (DerivedCategory.Q.obj X)) : P (DerivedCategory.Q.obj Y) := by
  let L := (cochainShift k X n m e).toDGShift
  have hX : P (DerivedCategory.Q.obj (X⟦n⟧)) :=
    P.prop_of_iso ((DerivedCategory.Q.commShiftIso n).symm.app X) (P.le_shift n _ h)
  have r := derived_retract (S.hom.comp L.inv e) (L.hom.comp S.inv e) (by
    rw [DGExt.comp_assoc _ _ _ e (add_zero m) (by omega),
      ← DGExt.comp_assoc L.inv L.hom S.inv (show m + n = 0 by omega) e (by omega),
      L.inv_hom, DGExt.id_comp, S.hom_inv])
  exact P.prop_of_retract r.some hX

/- If `X` and `Y` lie in `P` in the derived category, so does the cone of `f`. -/
theorem prop_cone {f : DGHom k 0 X Y} (K : DGCone f Z)
    (hx : P (DerivedCategory.Q.obj X)) (hy : P (DerivedCategory.Q.obj Y)) :
    P (DerivedCategory.Q.obj Z) := by
  obtain ⟨g, L⟩ := closedCochainCone f K.closed
  have h := P.ext_of_isTriangulatedClosed₃ _
    (DerivedCategory.mappingCone_triangle_distinguished g) hx hy
  have r := derived_retract (DGExt.mk (transferCone K L) (transfer_closed K L))
    (DGExt.mk (transferCone L K) (transfer_closed L K)) (by
      rw [DGExt.mk_comp_mk, DGExt.id]
      congr 1
      exact transfer_inverse K L)
  exact P.prop_of_retract r.some h

end Property

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
