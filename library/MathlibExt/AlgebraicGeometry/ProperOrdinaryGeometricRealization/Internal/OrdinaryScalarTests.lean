/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryTestBase
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGScalarWeight
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCochainAdjunction

/-!
# The scalar family on an ordinary test

A family acting by the prescribed scalar on every local section is automatically a linear
family of closed cochains. The same holds for its mates after the target augmentation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
open CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

universe u v w

/- The `k`-algebra `A`, as a module over the large copy of `k`. -/
abbrev raised {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) : ModuleCat.{u + 1}
    (LargeScalar k) :=
  (coefficientLift k).obj (ModuleCat.of k A)

section Descent

variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k} {W : DGCat k}

/- The map from a lifted module back to the module. -/
private def down (M : ModuleCat.{u} k) : (coefficientLift k).obj M →ₛₗ[
    (ULift.ringEquiv : LargeScalar k ≃+* k).toRingHom] M where
  toFun x := x.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- A vanishing sum of tensors over the large scalars vanishes after mapping down to `k`. -/
theorem cycle_down (U : CochainLiftModel k) (i j : W) {l : ℕ} {n : ℤ}
    (x : Fin l → DGHom (LargeScalar k) (C := liftedDGCategory U W) n (ULift.up i) (ULift.up j))
    (a : Fin l → raised A)
    (h : ∑ z, dgDifferential (LargeScalar k) n (x z) ⊗ₜ[LargeScalar k] a z = 0) :
    ∑ z, dgDifferential k (X := i) (Y := j) n (x z).down ⊗ₜ[k] (a z).down = 0 := by
  let M := (dgHomComplex k i j).X (n + 1)
  let f := TensorProduct.map (down M) (down (ModuleCat.of k A))
  have he := congrArg f h
  rw [map_sum, map_zero] at he
  exact he

end Descent

section Scalars

variable {X : SourceSpace.{u}} [SiteSource X] {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
    (f : k ⟶ ordinaryRing A) (π : X.sheaf ⟶ represented.obj (Spec (ordinaryRing A)))
    (S : ScalarLinearitySource k (π ≫ represented.map (Spec.map f)))
    (Z : geometricDG S) (τ : A → DGHom (LargeScalar k) 0 Z Z)
    (hτ : ∀ (a : A) (p : ℤ) (W : EtaleChart X) (s : (Z.X p).val.obj (op W)),
      ((((τ a : Cochain Z Z 0).v p p (add_zero p)).val.app (op W)).hom s) =
        (chartScalarMap (ordinaryRing A) π W a) • s)

omit [SiteSource X] in
private theorem scalar_comp (W : EtaleChart X) (r : k) :
    chartScalarMap k (π ≫ represented.map (Spec.map f)) W r =
      chartScalarMap (ordinaryRing A) π W (f.hom r) := by
  have e : chartStructuralMap (π ≫ represented.map (Spec.map f)) W =
      chartStructuralMap π W ≫ Spec.map f := by
    apply represented.map_injective
    rw [Functor.map_comp, chartStructuralMap_normalized, chartStructuralMap_normalized,
      Category.assoc]
  have h := Scheme.ΓSpecIso_inv_naturality f
  rw [chartScalarMap, chartScalarMap, e, op_comp, Functor.map_comp]
  exact congrArg (fun g => (Scheme.Γ.map (chartStructuralMap π W).op).hom (g.hom r)) h.symm

include hτ in
/- If the `τ a` act as scalars on sections, they are closed. -/
theorem scalar_closed (a : A) : dgDifferential (LargeScalar k) 0 (τ a) = 0 := by
  let lin := S.linear
  rw [dgDifferential_linearHomComplex]
  refine Cochain.ext _ _ fun p q e => ?_
  erw [δ_zero_cochain_v, Cochain.zero_v, sub_eq_zero]
  apply SheafOfModules.hom_ext
  ext W s
  let d := ((Z.d p q).val.app W).hom
  change d _ = _
  exact (congrArg d (hτ a p W.unop s)).trans ((d.map_smul _ _).trans (hτ a q W.unop (d s)).symm)

include hτ in
/- If the `τ a` act as scalars on sections, `τ` is additive. -/
theorem scalar_add (a a' : A) : τ (a + a') = τ a + τ a' := by
  let lin := S.linear
  refine Cochain.ext _ _ fun p q e => ?_
  obtain rfl : q = p := by omega
  rw [Cochain.add_v]
  apply SheafOfModules.hom_ext
  ext W s
  refine (hτ _ _ W.unop s).trans ?_
  rw [map_add, add_smul]
  exact congrArg₂ (· + ·) (hτ _ _ W.unop s).symm (hτ _ _ W.unop s).symm

include hτ in
/- If the `τ a` act as scalars on sections, `τ` commutes with the scalars of `k`. -/
theorem scalar_smul (hf : ∀ r, f.hom r = algebraMap k A r) (c : LargeScalar k) (a : A) :
    τ (c.down • a) = c • τ a := by
  let lin := S.linear
  refine Cochain.ext _ _ fun p q e => ?_
  obtain rfl : q = p := by omega
  rw [Cochain.smul_v]
  apply SheafOfModules.hom_ext
  ext W s
  refine (hτ _ _ W.unop s).trans ?_
  refine Eq.trans ?_ (S.normalized _ _ _ c W.unop s).symm
  rw [Algebra.smul_def, map_mul, mul_smul, scalar_comp, hf, hτ]

end Scalars

section Mates

variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}
    {C : Type v} {D : Type w} [Category.{u + 1} C] [Category.{u + 1} D]
    [Preadditive C] [Preadditive D] [Linear (LargeScalar k) C] [Linear (LargeScalar k) D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (H : F ⊣ G)
    (R : EnrichedFunctor (Cochains (LargeScalar k)) (CochainComplex C ℤ) (CochainComplex D ℤ))
    (obj : ∀ X, R.obj X = applied F X) {X : CochainComplex C ℤ} {Y : CochainComplex D ℤ}
    (hom : ∀ a : DGHom (LargeScalar k) 0 X X,
      HEq (R.dgMap 0 a) ((a : Cochain X X 0).map F))
    (c : DGHom (LargeScalar k) 0 (R.obj X) Y) (τ : A → DGHom (LargeScalar k) 0 Y Y)
    (ha : ∀ a a', τ (a + a') = τ a + τ a')
    (hs : ∀ (r : LargeScalar k) (a : A), τ (r.down • a) = r • τ a)

/- The action of the scalars `A` on `Y`, as maps out of `X` through the adjunction. -/
def coefficients : raised A →ₗ[LargeScalar k] DGHom (LargeScalar k) 0 X (applied G Y) where
  toFun a := normalizedMate H (LargeScalar k) R obj X Y 0
    (dgComp (LargeScalar k) c (τ a.down) (add_zero 0))
  map_add' a a' := by
    rw [show (a + a').down = a.down + a'.down by rfl, ha, dgComp_add, map_add]
  map_smul' r a := by
    rw [show (r • a).down = r.down • a.down by rfl, hs, dgComp_smul, RingHom.id_apply,
      normalizedMate_smul H (LargeScalar k) R obj hom]

/- The maps given by `coefficients` are closed. -/
theorem coefficients_closed (hc : dgDifferential (LargeScalar k) 0 c = 0)
    (hτ : ∀ a, dgDifferential (LargeScalar k) 0 (τ a) = 0) (x : raised A) :
    dgDifferential (LargeScalar k) 0 (coefficients H R obj hom c τ ha hs x) = 0 := by
  simp only [coefficients, LinearMap.coe_mk, AddHom.coe_mk, normalizedMate_d,
    DGExt.dgComp_closed hc (hτ _) (add_zero 0), map_zero]

end Mates

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
