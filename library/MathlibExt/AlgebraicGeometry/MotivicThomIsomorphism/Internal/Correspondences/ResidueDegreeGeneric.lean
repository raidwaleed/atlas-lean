/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.LineExcision.Charpoly
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The residue degree at the generic point is the rank

For an injective map of domains `φ : R → C`, the degree of `Spec C → Spec R` at the generic point
is the rank of `C` over `R` (`residueDegree_SpecMap_genericPoint`): the residue fields at the
generic points are fraction fields (`isFractionRing_specEval`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Projection
open _root_.AlgebraicGeometry CategoryTheory

/- The evaluation of the ring `R` at a point of `Spec R`. -/
public noncomputable def specEval (R : CommRingCat.{0}) (y : Spec R) :
    R →+* (Spec R).residueField y :=
  (CommRingCat.ofHom (algebraMap R y.asIdeal.ResidueField) ≫
    (Scheme.Spec.residueFieldIso R y).inv).hom

private theorem specEval_eq (R : CommRingCat.{0}) (y : Spec R) (r : R) :
    specEval R y r = (Spec R).Γevaluation y ((Scheme.ΓSpecIso R).inv r) :=
  (congrArg (fun f => f.hom r) (Scheme.Spec.algebraMap_residueFieldIso_inv R y)).trans rfl

/- **The residue field at the zero ideal is the fraction field.** -/
private theorem isFractionRing_specEval (R : CommRingCat.{0}) [IsDomain R] (y : Spec R)
    (hy : y.asIdeal = ⊥) :
    letI := (specEval R y).toAlgebra
    IsFractionRing R ((Spec R).residueField y) := by
  let := (specEval R y).toAlgebra
  have key : ∀ (p : Ideal R) [p.IsPrime], p = ⊥ → IsFractionRing R p.ResidueField := by
    intro p _ hp
    subst hp
    infer_instance
  have := key y.asIdeal hy
  let e : y.asIdeal.ResidueField ≃ₐ[R] (Spec R).residueField y :=
    { (Scheme.Spec.residueFieldIso R y).commRingCatIsoToRingEquiv.symm with
      commutes' := fun r => rfl }
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors R) e

/- **The residue degree at the generic point is the rank.** -/
public theorem residueDegree_SpecMap_genericPoint {R C : CommRingCat.{0}} [IsDomain R]
    [IsDomain C] (φ : R ⟶ C) (hinj : Function.Injective φ.hom) :
    (Spec.map φ).residueDegree (genericPoint (Spec C)) =
      letI := φ.hom.toAlgebra; Module.finrank R C := by
  let := φ.hom.toAlgebra
  have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).2 hinj
  set x := genericPoint (Spec C) with hxdef
  have hx : x.asIdeal = ⊥ := by
    rw [hxdef, genericPoint_eq_bot_of_affine C]
    rfl
  have hfx : ((Spec.map φ) x).asIdeal = ⊥ := by
    change Ideal.comap φ.hom x.asIdeal = ⊥
    rw [hx, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 hinj
  let aR := (specEval R ((Spec.map φ) x)).toAlgebra
  let aC := (specEval C x).toAlgebra
  have hR := isFractionRing_specEval R _ hfx
  have hC := isFractionRing_specEval C x hx
  have hcomp (r : R) :
      (Spec.map φ).residueFieldMap x (specEval R _ r) = specEval C x (φ r) := by
    rw [specEval_eq, specEval_eq, Scheme.Γevaluation_naturality_apply]
    congr 1
    exact (congrArg (fun f => f.hom r) (Scheme.ΓSpecIso_inv_naturality φ)).symm
  let i : (Spec R).residueField ((Spec.map φ) x) ≃+* FractionRing R :=
    (IsLocalization.algEquiv (nonZeroDivisors R) _ (FractionRing R)).toRingEquiv
  let j : (Spec C).residueField x ≃+* FractionRing C :=
    (IsLocalization.algEquiv (nonZeroDivisors C) _ (FractionRing C)).toRingEquiv
  let := FractionRing.liftAlgebra R (FractionRing C)
  have := FractionRing.isScalarTower_liftAlgebra R (FractionRing C)
  unfold Scheme.Hom.residueDegree
  let : Algebra ((Spec R).residueField ((Spec.map φ) x)) ((Spec C).residueField x) :=
    ((Spec.map φ).residueFieldMap x).hom.toAlgebra
  refine (Algebra.finrank_eq_of_equiv_equiv i j ?_).trans
    (IsFractionRing.finrank_eq R (FractionRing R) C (FractionRing C))
  apply IsLocalization.ringHom_ext (nonZeroDivisors R)
  ext r
  change algebraMap (FractionRing R) (FractionRing C) (i (algebraMap R _ r)) =
    j ((Spec.map φ).residueFieldMap x (specEval R _ r))
  rw [hcomp]
  change algebraMap (FractionRing R) (FractionRing C) (IsLocalization.algEquiv (nonZeroDivisors R) _
      (FractionRing R) (algebraMap R _ r)) =
    IsLocalization.algEquiv (nonZeroDivisors C) _ (FractionRing C) (algebraMap C _ (φ r))
  rw [AlgEquiv.commutes, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply R C (FractionRing C)]
  rfl

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Projection
