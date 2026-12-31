/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightLifting

/-!
# Factorisation of the coefficient projection

The scalar projection out of any projective weight can be split by testing an ordinary
copower by a K-projective complex over the ground ring. This avoids assuming that the Hom
complexes of the frame are termwise flat. The only lifting is through the given resolution
evaluated at the index of the chosen test.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Scalar

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

universe u v t w
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {E : ModuleCat.{v} k} {W : DGCat k}

/- The module `E`, as a complex in degree `0`. -/
abbrev concentrated (E : ModuleCat.{v} k) := (HomologicalComplex.single _ (.up ℤ) 0).obj E

/- The chain map from `E` in degree `0` given by closed morphisms. -/
def fromScalars {C : Type u} [DGCategory k C] {X Z : C}
    (f : E →ₗ[k] DGHom k 0 X Z) (hf : ∀ e, dgDifferential k 0 (f e) = 0) :
    concentrated E ⟶ dgHomComplex k X Z :=
  HomologicalComplex.mkHomFromSingle (ModuleCat.ofHom f) (by
    intro n h
    obtain rfl : n = 0 + 1 := h.symm
    ext e
    exact hf e)

private def insert (E : ModuleCat.{v} k) (j : W) :
    E →ₗ[k] DGHom k 0 (rep j) (weight E j) :=
  (value E j j 0).symm.toLinearMap.comp ((TensorProduct.mk k _ _) (dgId k j))

private theorem insert_closed (E : ModuleCat.{v} k) (j : W) (x : E) :
    dgDifferential k 0 (insert E j x) = 0 := by
  apply (value E j j _).injective
  rw [value_d, map_zero]
  change (dgDifferential k (X := j) (Y := j) 0).rTensor E
    (value E j j 0 ((value E j j 0).symm (dgId k j ⊗ₜ[k] x))) = 0
  rw [LinearEquiv.apply_symm_apply, LinearMap.rTensor_tmul, dgDifferential_dgId,
    TensorProduct.zero_tmul]

variable {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {V : EnrichedFunctor (Cochains k) W (CochainComplex A ℤ)} {j : W}
    {I : Type t} {r : I → W} {Y Z : CochainComplex A ℤ}
    (b : E →ₗ[k] DGHom k 0 (V.obj j) Y) (hb : ∀ x, dgDifferential k 0 (b x) = 0)

private def transform (V : EnrichedFunctor (Cochains k) W (CochainComplex A ℤ)) {j : W} {Y :
    CochainComplex A ℤ}
    (b : E →ₗ[k] DGHom k 0 (V.obj j) Y) (hb : ∀ x, dgDifferential k 0 (b x) = 0) :
    dgHomComplex k (rep j) (weight E j) ⟶ dgHomComplex k (V.obj j) Y :=
  (dgRepresentableHomIso k j (weight E j).toEnrichedFunctor).hom ≫ pairingMap V b hb j

private theorem insert_transform :
    fromScalars (insert E j) (insert_closed E j) ≫ transform V b hb = fromScalars b hb := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, fromScalars, fromScalars, HomologicalComplex.mkHomFromSingle_f,
    HomologicalComplex.mkHomFromSingle_f, Category.assoc]
  congr 1
  ext x
  change pairing V b j 0 (((dgRepresentableHomIso k j (weight E j).toEnrichedFunctor).hom.f 0).hom
    (insert E j x)) = b x
  rw [dgRepresentableHomIso_hom_f_apply]
  change pairing V b j 0 (value E j j 0 ((value E j j 0).symm (dgId k j ⊗ₜ[k] x))) = b x
  rw [LinearEquiv.apply_symm_apply, pairing_tmul, EnrichedFunctor.dgMap_dgId, dgId_dgComp]

variable (i : I) (b : E →ₗ[k] DGHom k 0 (V.obj (r i)) Y)
    (hb : ∀ x, dgDifferential k 0 (b x) = 0)
    (R : Resolution V r E (r i)) {P : Cochains k} (L : Copower P (V.obj (r i)) Z)

private abbrev projMap := projection b hb R.colimit R.map R.closed

private theorem desc_factor (g : P ⟶ dgHomComplex k (rep (r i)) R.module) :
    L.descMap (g ≫ R.colimit.legComplex i) ≫ projMap i b hb R =
      L.descMap (g ≫ postMap _ R.map R.closed ≫ transform V b hb) := by
  apply L.descMap_ext
  intro p x
  rw [Cochain.ofHom_comp]
  have comp (X U Y : CochainComplex A ℤ) (f : X ⟶ U) (h : U ⟶ Y) :
      (Cochain.ofHom f).comp (Cochain.ofHom h) (add_zero 0) = dgComp k (p := 0) (q := 0)
        (X := X) (Y := U) (Z := Y) (Cochain.ofHom f) (Cochain.ofHom h) (add_zero 0) := by
    rw [dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
  rw [comp, ← dgComp_assoc k _ _ _ (add_zero p) (add_zero 0) (by omega), Copower.leg_descMap]
  refine (proj_legs b hb R.colimit R.map R.closed i ((g.f p).hom x)).trans ?_
  change _ = pairing V b (r i) p
    (((dgRepresentableHomIso k (r i) (weight E (r i)).toEnrichedFunctor).hom.f p).hom
      (dgComp k ((g.f p).hom x) R.map (add_zero p)))
  rw [dgRepresentableHomIso_hom_f_apply]
  rfl

private theorem projection_factors [P.IsKProjective] (a : P ⟶ concentrated E) :
    ∃ u : Z ⟶ R.complex, Nonempty (Homotopy (u ≫ projMap i b hb R)
      (L.descMap (a ≫ fromScalars b hb))) := by
  have hq := postMap_quasiIso (rep (r i)) R.map R.closed (R.iso i)
  obtain ⟨g, ⟨h⟩⟩ := lift_acyclic (a ≫ fromScalars (insert E (r i)) (insert_closed E (r i)))
    (postMap (rep (r i)) R.map R.closed)
  refine ⟨L.descMap (g ≫ R.colimit.legComplex i), ?_⟩
  rw [desc_factor]
  have e := h.compRight (transform V b hb)
  rw [Category.assoc, Category.assoc, insert_transform] at e
  exact L.descMap_homotopy e

/- If the map out of the copower is a quasi-isomorphism, `SplitOn b hb R` holds. -/
theorem split_of_copower [P.IsKProjective] (a : P ⟶ concentrated E)
    (ha : QuasiIso (L.descMap (a ≫ fromScalars b hb))) : SplitOn b hb R := by
  obtain ⟨u, ⟨h⟩⟩ := projection_factors i b hb R L a
  refine ⟨inv (DerivedCategory.Q.map (L.descMap (a ≫ fromScalars b hb))) ≫
    DerivedCategory.Q.map u, ?_⟩
  rw [Category.assoc, ← Functor.map_comp, DerivedCategory.Q_map_eq_of_homotopy _ h,
    IsIso.inv_hom_id]

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation.Scalar
