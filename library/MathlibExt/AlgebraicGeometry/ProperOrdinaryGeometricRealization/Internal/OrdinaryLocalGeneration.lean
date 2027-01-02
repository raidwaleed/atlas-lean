/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryChartSupports
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.UnboundedFiltration

/-!
# Local generation of the tests and their inverse images

Filter a bounded complex whose terms are retracts of finite sums of copies of a fixed object.
Its derived class belongs to the thick closure of that object in degree zero. This applies
both to the strict presentations and to their degreewise inverse images. The invertible
counits let us read off the same result for the actual chosen representatives.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.BoundedFiltration
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport
open HomologicalComplex

universe u v w
attribute [local instance] HasDerivedCategory.standard

section Bounded

variable {A : Type w} [Category.{v} A] [Abelian A] (P : ObjectProperty (DerivedCategory A))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]

private theorem contains_bounded {X : CochainComplex A ℤ} (a b : ℤ) [X.IsStrictlyGE a]
    [X.IsStrictlyLE b]
    (M : A) (hm : P (DerivedCategory.Q.obj ((single A (.up ℤ) 0).obj M)))
    (ht : ∀ i, ∃ n : ℕ, Nonempty (Retract (X.X i) (∐ fun _ : Fin n => M))) :
    P (DerivedCategory.Q.obj X) := by
  refine bounded (derived_closed P) X a b ?_
  intro i _ _
  obtain ⟨n, ⟨r⟩⟩ := ht i
  exact (derived_closed P).retract (r.map (single A (.up ℤ) i))
    (single_sum (derived_closed P) (fun _ : Fin n => M) i (fun _ => contains_term P hm i))

end Bounded

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} {S : CommRingCat.{u}}
    (J : AffineEtaleModuleSource O S) {X : Scheme.{u}} {g : X ⟶ Spec S}
    (H : EtaleRingedMapSource O g) (d : EtaleDerivedPullbackSource H)

/- The complex associated to a strict perfect complex lies in `localThick`. -/
theorem strict_built (P : StrictPerfectComplex S) :
    localThick O (Spec S) (associatedEtaleDerived J P.complex) := by
  let V := associatedEtaleComplex J P.complex
  have h₁ : V.IsStrictlyGE P.lower := (CochainComplex.isStrictlyGE_iff V _).2 fun i hi =>
    J.functor.map_isZero (P.outside i (.inl hi))
  have h₂ : V.IsStrictlyLE P.upper := (CochainComplex.isStrictlyLE_iff V _).2 fun i hi =>
    J.functor.map_isZero (P.outside i (.inr hi))
  intro Q _ _ _ hQ
  refine contains_bounded Q (X := V) P.lower P.upper (line O (Spec S)) (hQ PUnit.unit) ?_
  intro i
  have := P.finite i
  have := P.projective i
  obtain ⟨n, ⟨r⟩⟩ := term_retract J (P.complex.X i)
  let R := etaleStructureRing O (Spec S)
  let : HasColimitsOfShape (Discrete (Fin n)) (EtaleModules O (Spec S)) :=
    @HasFiniteColimits.out _ _ (by infer_instance) _ _ _
  exact ⟨n, ⟨r.trans (Retract.ofIso (Sigma.mapIso (fun _ : Fin n => (unitCell R).symm)))⟩⟩

private theorem strict_inverse_built (P : StrictPerfectComplex S) :
    localThick O X
      (DerivedCategory.Q.obj ((inverseComplex H).obj (associatedEtaleComplex J P.complex))) := by
  let V : CochainComplex (EtaleModules O X) ℤ := (inverseComplex H).obj
    (associatedEtaleComplex J P.complex)
  let F := J.functor ⋙ etaleModulePullback H
  have h₁ : V.IsStrictlyGE P.lower := (CochainComplex.isStrictlyGE_iff V _).2 fun i hi =>
    F.map_isZero (P.outside i (.inl hi))
  have h₂ : V.IsStrictlyLE P.upper := (CochainComplex.isStrictlyLE_iff V _).2 fun i hi =>
    F.map_isZero (P.outside i (.inr hi))
  intro Q _ _ _ hQ
  refine contains_bounded Q (X := V) P.lower P.upper (line O X) (hQ PUnit.unit) ?_
  intro i
  have := P.finite i
  have := P.projective i
  obtain ⟨n, ⟨r⟩⟩ := term_retract J (P.complex.X i)
  exact ⟨n, ⟨(r.map (etaleModulePullback H)).trans (Retract.ofIso (pullFreeLine H n))⟩⟩

/- The inverse image of an affine perfect complex lies in `localThick`. -/
theorem inverse_built {V : CochainComplex (EtaleModules O (Spec S)) ℤ}
    {Y : CochainComplex (EtaleModules O X) ℤ}
    (hv : IsAffinePerfect J (DerivedCategory.Q.obj V))
    (hc : IsIso ((etaleDerivedPullbackCounit d).app V))
    (t : (inverseComplex H).obj V ⟶ Y) [QuasiIso t] :
    localThick O X (DerivedCategory.Q.obj Y) := by
  obtain ⟨P, ⟨e⟩⟩ := hv
  have h := strict_counit J d P
  let a := (asIso ((etaleDerivedPullbackCounit d).app (associatedEtaleComplex J P.complex))).symm ≪≫
    (etaleDerivedPullback d).mapIso e.symm ≪≫ asIso ((etaleDerivedPullbackCounit d).app V) ≪≫
    asIso (DerivedCategory.Q.map t)
  intro Q _ _ _ hQ
  exact Q.prop_of_iso a (strict_inverse_built J H P Q hQ)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction
