/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCopowerComparison
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCopowerMap
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.LocalAcyclicity
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryAffineSections
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryChartAlgebra
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryCharts
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryScalarTests
import MathlibExt.AlgebraicGeometry.SpaceFamilyModuleStalks

/-!
# The coefficient comparison on a chart

The local comparison of coefficients on a chart, and its reduction to an affine square.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Linear restriction of copowers to a small étale chart

The coefficient on a test over the chart is pulled back along the composite structural map.
This action makes the exact restriction functor linear over the original lifted coefficient
ring, and its right adjoint allows us to transport a copower along restriction.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open scoped AlgebraicGeometry

universe u

section Action

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) {U : Scheme.{u}} {k : CommRingCat.{u}}
    (s : U ⟶ Spec k)

/- The action of the scalars `k` on the functions of an étale scheme over `U`. -/
def scalar (V : U.Etale) : LargeScalar k →+* ((etaleStructurePresheaf U).obj (op V)) :=
  (((Scheme.ΓSpecIso k).inv ≫ (V.hom ≫ s).appTop).hom).comp ULift.ringEquiv.toRingHom

private theorem scalar_map {V W : U.Etale} (a : V ⟶ W) (c : LargeScalar k) :
    ((etaleStructurePresheaf U).map a.op).hom (scalar s W c) = scalar s V c := by
  have e : (Scheme.ΓSpecIso k).inv ≫ (W.hom ≫ s).appTop ≫ a.left.appTop =
      (Scheme.ΓSpecIso k).inv ≫ (V.hom ≫ s).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Category.assoc a.left, MorphismProperty.Over.w]
  exact congrArg (fun t => t.hom c.down) e

variable {O} {M N : EtaleModules O U}

/- The multiple of a map of étale modules by a scalar. -/
def scale (c : LargeScalar k) (f : M ⟶ N) : M ⟶ N :=
  ⟨{ app V := ModuleCat.ofHom
       { toFun := fun x => scalar s V.unop c • (f.val.app V).hom x
         map_add' := fun x y => by rw [map_add, smul_add]
         map_smul' := fun r x => by
           rw [map_smul, RingHom.id_apply, smul_smul, smul_smul]
           have comm (a b : (etaleStructureRing O U).obj.obj V) : a * b = b * a :=
             mul_comm (show Γ(V.unop.left, ⊤) from a) (show Γ(V.unop.left, ⊤) from b)
           exact congrArg (fun t : (etaleStructureRing O U).obj.obj V => t • (f.val.app V).hom x)
             (comm _ r) }
     naturality := by
       intro V W a
       ext x
       have h := PresheafOfModules.naturality_apply f.val a x
       change scalar s W.unop c • (f.val.app W).hom ((M.val.map a).hom x) =
         (N.val.map a).hom (scalar s V.unop c • (f.val.app V).hom x)
       have e : ((etaleStructureRing O U).obj.map a).hom (scalar s V.unop c) =
           scalar s W.unop c := scalar_map s a.unop c
       rw [N.val.map_smul, e, h] }⟩

/- The module structure over the scalars on maps of étale modules. -/
@[instance_reducible]
def module (M N : EtaleModules O U) : Module (LargeScalar k) (M ⟶ N) where
  smul := scale s
  one_smul f := by
    apply SheafOfModules.hom_ext; ext V x
    change (scalar s V.unop 1) • (f.val.app V).hom x = _
    rw [map_one, one_smul]
  mul_smul a b f := by
    apply SheafOfModules.hom_ext; ext V x
    change (scalar s V.unop (a * b)) • (f.val.app V).hom x = _
    rw [map_mul, mul_smul]
    rfl
  smul_zero a := by
    apply SheafOfModules.hom_ext; ext V x
    change (scalar s V.unop a) • (0 : N.val.obj V) = 0
    rw [smul_zero]
  smul_add a f g := by
    apply SheafOfModules.hom_ext; ext V x
    change (scalar s V.unop a) • ((f.val.app V).hom x + (g.val.app V).hom x) = _
    rw [smul_add]
    rfl
  add_smul a b f := by
    apply SheafOfModules.hom_ext; ext V x
    change (scalar s V.unop (a + b)) • (f.val.app V).hom x = _
    rw [map_add, add_smul]
    rfl
  zero_smul f := by
    apply SheafOfModules.hom_ext; ext V x
    change (scalar s V.unop 0) • (f.val.app V).hom x = 0
    rw [map_zero, zero_smul]

variable (O) in
/- The linear structure over the scalars on étale modules. -/
@[instance_reducible]
def linear : Linear (LargeScalar k) (EtaleModules O U) where
  homModule := module s
  smul_comp _ _ _ c f g := by
    apply SheafOfModules.hom_ext; ext V x
    exact (g.val.app V).hom.map_smul (scalar s V.unop c) ((f.val.app V).hom x)
  comp_smul _ _ _ _ _ _ := by apply SheafOfModules.hom_ext; ext; rfl

end Action

section Restrict

variable {X : SourceSpace.{u}} [SiteSource X] {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    {U : EtaleChart X} {k : CommRingCat.{u}} {π : X.sheaf ⟶ represented.obj (Spec k)}
    (R : ChartRestrictionSource O U) (S : ScalarLinearitySource k π)

private theorem chart_structure (V : U.scheme.Etale) :
    chartStructuralMap π (R.reindex.obj V) = down R V ≫ V.hom ≫ chartStructuralMap π U := by
  apply represented.map_injective
  rw [Functor.map_comp, Functor.map_comp, chartStructuralMap_normalized,
    chartStructuralMap_normalized, ← Category.assoc (represented.map V.hom), ← up_map R V,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, down_up, CategoryTheory.Functor.map_id,
    Category.id_comp]

private theorem scalar_reindex (V : U.scheme.Etale) (c : LargeScalar k) :
    letI := R.continuous
    (R.ringMap.hom.app (op V)).hom (scalar (chartStructuralMap π U) V c) =
      chartScalarMap k π (R.reindex.obj V) c.down := by
  rw [R.ringMap_eq, chartScalarMap, chart_structure R, op_comp, Functor.map_comp]
  rfl

/- Restriction of modules to the chart is linear over the base ring. -/
theorem linear_restriction : letI := S.linear
    letI := linear O (chartStructuralMap π U)
    (chartModuleRestriction R).Linear (LargeScalar k) := by
  let lin := S.linear
  let lin' := linear O (chartStructuralMap π U)
  constructor
  intro M N f c
  apply SheafOfModules.hom_ext
  ext V x
  exact (S.normalized M N f c (R.reindex.obj V.unop) x).trans
    (congrArg (fun a => a • (f.val.app _).hom x) (scalar_reindex (π := π) R V.unop c).symm)

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction

private def copower {P : Cochains (LargeScalar k)} {V Z : geometricDG S} (L : Copower P V Z) :
    letI := linear O (chartStructuralMap π U)
    Copower P (applied (chartModuleRestriction R) V) (applied (chartModuleRestriction R) Z) := by
  letI := S.linear
  letI := linear O (chartStructuralMap π U)
  letI := linear_restriction R S
  let F := chartModuleRestriction R
  letI : F.IsLeftAdjoint := module_left_adjoint R
  let adj := Adjunction.ofIsLeftAdjoint F
  letI : F.rightAdjoint.Additive :=
    { map_add := fun {M N f g} => by
        apply (adj.homEquiv (F.rightAdjoint.obj M) N).symm.injective
        have e (t : M ⟶ N) : F.map (F.rightAdjoint.map t) ≫ adj.counit.app N =
            adj.counit.app M ≫ t := adj.counit.naturality t
        rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply,
          F.map_add, Preadditive.add_comp,
          e, e, e, Preadditive.comp_add] }
  exact Copower.map L adj

end Restrict

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Restricting the coefficient comparison to a chart

Applying the chart restriction to the map of the coefficient copower is the same as forming
the copower map on the chart, with the coefficient family restricted termwise.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.DGSource
open CochainComplex CochainComplex.HomComplex

universe u

variable {X : SourceSpace.{u}} [SiteSource X] {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    {U : EtaleChart X} {k : CommRingCat.{u}} {π : X.sheaf ⟶ represented.obj (Spec k)}
    (R : ChartRestrictionSource O U) (S : ScalarLinearitySource k π)
    {A : CommAlgCat.{u} k} {P : Cochains (LargeScalar k)} {V Z Y : geometricDG S}
    (b : raised A →ₗ[LargeScalar k] DGHom (LargeScalar k) 0 V Y)
    (hb : ∀ x, dgDifferential (LargeScalar k) 0 (b x) = 0)

/- The action of the scalars `A` on the restricted complexes. -/
def restricted : letI := linear O (chartStructuralMap π U)
    raised A →ₗ[LargeScalar k] DGHom (LargeScalar k) 0 (applied (chartModuleRestriction R) V)
      (applied (chartModuleRestriction R) Y) := by
  letI := S.linear
  letI := linear O (chartStructuralMap π U)
  letI := linear_restriction R S
  exact (Copower.onHom (chartModuleRestriction R) V Y 0).comp b

private theorem restricted_apply (a : raised A) : letI := linear O (chartStructuralMap π U)
    restricted R S b a = (b a : Cochain V Y 0).map (chartModuleRestriction R) := rfl

include hb in
/- The restricted coefficients `restricted R S b a` are closed. -/
theorem restricted_closed (a : raised A) : letI := linear O (chartStructuralMap π U)
    dgDifferential (LargeScalar k) 0 (restricted R S b a) = 0 := by
  let lin := S.linear
  let lin' := linear O (chartStructuralMap π U)
  let hf := linear_restriction R S
  exact Copower.onHom_closed (chartModuleRestriction R) b a (hb a)

private theorem restrict_desc (L : Copower P V Z) (a : P ⟶ Scalar.concentrated (raised A)) :
    letI := S.linear
    letI := linear O (chartStructuralMap π U)
    ((chartModuleRestriction R).mapHomologicalComplex (.up ℤ)).map
      (L.descMap (a ≫ Scalar.fromScalars b hb)) =
      (copower R S L).descMap (a ≫ Scalar.fromScalars (restricted R S b)
        (restricted_closed R S b hb)) := by
  let lin := S.linear
  let lin' := linear O (chartStructuralMap π U)
  let hf := linear_restriction R S
  exact Copower.map_scalar_desc (chartModuleRestriction R) L (copower R S L)
    (fun _ _ => rfl) b hb a

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## The local coefficient projection

On a fixed chart, the projection out of a scalar copower is compared to the corresponding
map entirely within the étale site of its scheme. In the target we use the direct image on
that site, not a choice of a complex representing its cohomology.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.DGSource
open CochainComplex CochainComplex.HomComplex

universe u v

section Post

variable {k : Type v} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {X Y Z T : CochainComplex A ℤ} {P : Cochains k}

/- Composition with a chain map `f`, on Hom complexes. -/
def post (k : Type v) [CommRing k] [Linear k A] (X : CochainComplex A ℤ) (f : Y ⟶ T) :=
  postMap (k := k) (Y := Y) (Z := T) X (Cochain.ofHom f : DGHom k 0 Y T)
    (by rw [dgDifferential_linearHomComplex, δ_ofHom])

/- The composite of `L.descMap a` and `f` is the map given by `a` followed by `f`. -/
theorem post_desc (L : Copower P X Z) (a : P ⟶ dgHomComplex k X Y) (f : Y ⟶ T) :
    L.descMap a ≫ f = L.descMap (a ≫ post k X f) := by
  apply L.descMap_ext
  intro p x
  have h : (Cochain.ofHom (L.descMap a ≫ f) : DGHom k 0 Z T) =
      dgComp k (X := Z) (Y := Y) (Z := T) (p := 0) (q := 0)
        (Cochain.ofHom (L.descMap a)) (Cochain.ofHom f) (add_zero 0) := by
    rw [Cochain.ofHom_comp, dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
  rw [h, ← dgComp_assoc k _ _ _ (add_zero p) _ (by omega), Copower.leg_descMap]
  rfl

end Post

variable {D : ProperSpaceSituation.{u}} {T' T : FamilyTest D} (f : T' ⟶ T)
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) {U : EtaleChart (familySpace D T)}
    (R : ChartRestrictionSource O U) (R' : ChartRestrictionSource O (chart f U))
    (L : EtaleRingedMapSource O (projection f U))

/- Pushforward of étale modules along `H` is additive. -/
instance pushScheme_additive {O : ∀ S : Scheme.{u}, EtaleStructureSource S}
    {X Y : Scheme.{u}} {g : X ⟶ Y} (H : EtaleRingedMapSource O g) : (pushScheme H).Additive where
  map_add {_ _ _ _} := by apply SheafOfModules.hom_ext; ext; rfl

/- The restriction to a chart of the direct image of `Y` is the pushforward of its restriction. -/
def complexDirect (Y : CochainComplex (Modules (familySpace D T')) ℤ) :
    applied (chartModuleRestriction R) (applied (direct f C) Y) ≅
      applied (pushScheme L) (applied (D := EtaleModules O (chart f U).scheme)
        (chartModuleRestriction R') Y) :=
  (NatIso.mapHomologicalComplex (directCommutes f C R R' L) (.up ℤ)).app Y

variable {k : CommRingCat.{u}} {π : (familySpace D T).sheaf ⟶ represented.obj (Spec k)}
    (S : ScalarLinearitySource k π) {A : CommAlgCat.{u} k} {V Z : geometricDG S}
    (Y : CochainComplex (Modules (familySpace D T')) ℤ)
    (b : raised A →ₗ[LargeScalar k] DGHom (LargeScalar k) (C := geometricDG S) 0 V
      (applied (direct f C) Y)) (hb : ∀ x, dgDifferential (LargeScalar k) 0 (b x) = 0)

/- The action of the scalars `A`, as a chain map to a Hom complex on the chart. -/
def localFamily : letI := linear O (chartStructuralMap π U)
    Scalar.concentrated (raised A) ⟶ dgHomComplex (LargeScalar k)
      (applied (chartModuleRestriction R) V)
      (applied (pushScheme L) (applied (D := EtaleModules O (chart f U).scheme)
        (chartModuleRestriction R') Y)) :=
  letI := linear O (chartStructuralMap π U)
  Scalar.fromScalars (restricted R S b) (restricted_closed R S b hb) ≫
    post (LargeScalar k) _ (complexDirect f C R R' L Y).hom

private theorem local_projection {K : Cochains (LargeScalar k)}
    (a : K ⟶ Scalar.concentrated (raised A))
    (M : Copower K V Z) :
    letI := S.linear
    letI := linear O (chartStructuralMap π U)
    QuasiIso (((chartModuleRestriction R).mapHomologicalComplex (.up ℤ)).map
      (M.descMap (a ≫ Scalar.fromScalars b hb))) ↔
      QuasiIso ((copower R S M).descMap (a ≫ localFamily f C R R' L S Y b hb)) := by
  let lin := S.linear
  let lin' := linear O (chartStructuralMap π U)
  rw [restrict_desc R S b hb, ← quasiIso_iff_comp_right _ (complexDirect f C R R' L Y).hom,
    post_desc, Category.assoc]
  rfl

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Input to the affine coefficient comparison

This isolates one complex on one affine chart. Its source is the actual replacement before
pullback, and its target a K-injective resolution after pullback. Neither a frame nor a choice
of module over the enveloping category is needed to state the comparison.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.DGSource
open CochainComplex CochainComplex.HomComplex

universe u
attribute [local instance] HasDerivedCategory.standard

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (A : CommAlgCat.{u} B.ring) (S : ScalarLinearitySource B.ring (affineProperProjection D B))
    (S' : ScalarLinearitySource B.ring (baseCoefficientProjection D B A))
    (Q : PullbackSystem.{u}) (F : RawPullbackDGSource Q (coefficientSourceMap D B A) B.ring
      (affineProperProjection D B) (baseCoefficientProjection D B A) S S')
    (V : geometricDG S) (Y : geometricDG S')

/- The direct image of `Y` along the coefficient base change. -/
abbrev chartImage : geometricDG S := applied (direct (coefficientToBase D B A) C) Y

/- The adjunction on Hom complexes for the coefficient base change. -/
abbrev chartTranspose : DGHom (LargeScalar B.ring) 0 (F.functor.obj V) Y →+
    DGHom (LargeScalar B.ring) 0 V (chartImage C D B A S S' Y) :=
  letI := S.linear
  letI := S'.linear
  normalizedMate (adjunction (coefficientToBase D B A) C (Q.module (coefficientSourceMap D B A)))
    (LargeScalar B.ring) F.functor F.object_eq V Y 0

variable (c : DGHom (LargeScalar B.ring) 0 (F.functor.obj V) Y)
    (τ : A → DGHom (LargeScalar B.ring) 0 Y Y)
    (b : raised A →ₗ[LargeScalar B.ring] DGHom (LargeScalar B.ring) 0 V (chartImage C D B A S S' Y))
    (hb : ∀ x, dgDifferential (LargeScalar B.ring) 0 (b x) = 0)

/- The hypotheses under which the local comparison holds for `c`. -/
structure ComparisonData : Prop where
  /- The derived pullback counit is an isomorphism at `V`. -/
  acyclic : IsIso ((pullCounit Q (coefficientSourceMap D B A)).app V)
  /- The complex `Y` is K-injective. -/
  injective : CochainComplex.IsKInjective Y
  /- The map `c` is closed. -/
  closed : c ∈ dgCycles (LargeScalar B.ring) (F.functor.obj V) Y
  /- The map `c` is a quasi-isomorphism. -/
  resolves : QuasiIso (closedCochainMap S' c closed)
  /- The maps `τ a` act on sections by multiplication by `a`. -/
  scalars : ∀ (a : A) (p : ℤ) (W : EtaleChart (coefficientSpace D B A)) (s : (Y.X p).val.obj
    (op W)),
    ((((τ a : Cochain Y Y 0).v p p (add_zero p)).val.app (op W)).hom s) =
      (chartScalarMap (ordinaryRing A) (coefficientProjection D B A) W a) • s
  /- The map `b` is the transpose of `c` followed by the scalars `τ`. -/
  normalized : ∀ x, b x = chartTranspose C D B A S S' Q F V Y
    (dgComp (LargeScalar B.ring) c (τ x.down) (add_zero 0))

variable (U : EtaleChart (familySpace D B.test))
    (H : EtaleRingedMapSource O (projection (coefficientToBase D B A) U))

/- The local comparison computes the direct image on the chart `U`. -/
def OnChart : Prop :=
  letI := linear O (chartStructuralMap (affineProperProjection D B) U)
  let R := C.chart _ U
  let R' := C.chart _ (chart (coefficientToBase D B A) U)
  let V' := applied (chartModuleRestriction R) V
  let β := localFamily (coefficientToBase D B A) C R R' H S Y b hb
  ∀ (K : Cochains (LargeScalar B.ring)) (a : K ⟶ Scalar.concentrated (raised A))
    (Z : CochainComplex (EtaleModules O U.scheme) ℤ) (L : Copower K V' Z),
    QuasiIso a → K.IsStrictlyLE 0 → (∀ n, Projective (K.X n)) → (∀ n, Small.{u} (K.X n)) →
    QuasiIso (L.descMap (a ≫ β))

/- On the chart `U`, the map out of the copower of a resolution is a quasi-isomorphism. -/
theorem from_chart (h : OnChart C D B A S S' V Y b hb U H)
    (K : Cochains (LargeScalar B.ring)) (a : K ⟶ Scalar.concentrated (raised A))
    (Z : geometricDG S) (L : Copower K V Z) (ha : QuasiIso a) (hle : K.IsStrictlyLE 0)
    (hp : ∀ n, Projective (K.X n)) (hs : ∀ n, Small.{u} (K.X n)) :
    letI := S.linear
    QuasiIso (((chartModuleRestriction (C.chart _ U)).mapHomologicalComplex (.up ℤ)).map
      (L.descMap (a ≫ Scalar.fromScalars b hb))) := by
  let lin := S.linear
  let lin' := linear O (chartStructuralMap (affineProperProjection D B) U)
  exact (local_projection (coefficientToBase D B A) C (C.chart _ U)
    (C.chart _ (chart (coefficientToBase D B A) U)) H S Y b hb a L).2
      (h K a _ (copower (C.chart _ U) S L) ha hle hp hs)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## The local comparison on homogeneous components

Transposing first on the space and then restricting gives the same map as restricting first
and transposing on the étale site of the chart. This is used for the augmentation and the
scalar multiples of the augmentation.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.DGSource
open CochainComplex CochainComplex.HomComplex

universe u v w
attribute [local instance] HasDerivedCategory.standard

section Exchange

variable {D : ProperSpaceSituation.{u}} {T' T : FamilyTest D} (f : T' ⟶ T)
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) {U : EtaleChart (familySpace D T)}
    (R : ChartRestrictionSource O U) (R' : ChartRestrictionSource O (chart f U))
    (L : EtaleRingedMapSource O (projection f U)) (P : ModulePullbackSource (familyMap f))

private theorem unit_square (M : Modules (familySpace D T)) :
    (chartModuleRestriction R).map ((adjunction f C P).unit.app M) ≫
        (directCommutes f C R R' L).hom.app (P.functor.obj M) =
      (etaleAdj L).unit.app ((chartModuleRestriction R).obj M) ≫
        (pushScheme L).map ((pullMate f C R R' L P).app M) :=
  unit_mateEquiv_symm (G := chartModuleRestriction R) (H := chartModuleRestriction R')
    (adjunction f C P) (etaleAdj L) (directCommutes f C R R' L).hom M

private theorem transpose_square {M : Modules (familySpace D T)} {N : Modules (familySpace D T')}
    (g : P.functor.obj M ⟶ N) :
    (chartModuleRestriction R).map ((adjunction f C P).homEquiv _ _ g) ≫
      (directCommutes f C R R' L).hom.app N =
    (etaleAdj L).homEquiv _ _ ((pullMate f C R R' L P).app M ≫
      (chartModuleRestriction R').map g) := by
  have h := (directCommutes f C R R' L).hom.naturality g
  simp only [Functor.comp_map] at h
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, Functor.map_comp, Category.assoc,
    h, ← Category.assoc, unit_square, Category.assoc, ← Functor.map_comp]

/- Pulling back a restricted complex is restricting its pullback. -/
def complexPullIso (V : CochainComplex (Modules (familySpace D T)) ℤ) :
    applied (etaleModulePullback L) (applied (chartModuleRestriction R) V) ≅
      applied (D := EtaleModules O (chart f U).scheme) (chartModuleRestriction R')
        (applied P.functor V) := by
  letI := pullMate_iso f C R R' L P
  letI hv : Functor.Additive (D := EtaleModules O (chartScheme f U)) (chartModuleRestriction R') :=
    inferInstanceAs ((chartModuleRestriction R').Additive)
  exact (NatIso.mapHomologicalComplex (asIso (pullMate f C R R' L P)) (.up ℤ)).app V

private theorem complex_square {V : CochainComplex (Modules (familySpace D T)) ℤ}
    {Y : CochainComplex (Modules (familySpace D T')) ℤ} (a : Cochain (applied P.functor V) Y 0) :
    ((DGCochainAdjunction.equiv (adjunction f C P) V Y 0 a).map
      (chartModuleRestriction R)).comp
        (Cochain.ofHom (complexDirect f C R R' L Y).hom) (add_zero 0) =
      DGCochainAdjunction.equiv (etaleAdj L) (applied
        (chartModuleRestriction R) V)
        (applied (D := EtaleModules O (chart f U).scheme) (chartModuleRestriction R') Y) 0
        ((Cochain.ofHom (complexPullIso f C R R' L P V).hom).comp
          (a.map (chartModuleRestriction R')) (zero_add 0)) := by
  refine Cochain.ext _ _ fun i j h => ?_
  have he : j = i := by omega
  subst j
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.map_v, equiv_v, equiv_v,
    Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.map_v]
  exact transpose_square f C R R' L P (a.v i (i + 0) rfl)

end Exchange

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## The chart augmentation after pullback

The chosen augmentation on the family restricts to a quasi-isomorphism from the termwise
scheme pullback. The local comparison on sections is the mate of this map, followed by the
ordinary action on the new chart.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.DGSource
open CochainComplex CochainComplex.HomComplex

universe u v w
attribute [local instance] HasDerivedCategory.standard

section Transport

variable {k : Type v} [CommRing k] {A : Type w} [Category.{v} A] [Abelian A] [Linear k A]
    {X X' Y : CochainComplex A ℤ}

private theorem adjust_ofHom (e : X = X') (a : X ⟶ Y) (b : DGHom k 0 Y Y) :
    adjust k e Y 0 (dgComp k (Cochain.ofHom a : DGHom k 0 X Y) b (add_zero 0)) =
      (Cochain.ofHom (eqToHom e.symm ≫ a)).comp (b : Cochain Y Y 0) (add_zero 0) := by
  subst X'
  rw [eqToHom_refl, Category.id_comp, dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero,
    one_smul]
  rfl

end Transport

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (A : CommAlgCat.{u} B.ring) (S : ScalarLinearitySource B.ring (affineProperProjection D B))
    (S' : ScalarLinearitySource B.ring (baseCoefficientProjection D B A))
    (Q : PullbackSystem.{u}) (F : RawPullbackDGSource Q (coefficientSourceMap D B A) B.ring
      (affineProperProjection D B) (baseCoefficientProjection D B A) S S')
    (V : geometricDG S) (Y : geometricDG S')
    (c : DGHom (LargeScalar B.ring) 0 (F.functor.obj V) Y)
    (τ : A → DGHom (LargeScalar B.ring) 0 Y Y)
    (b : raised A →ₗ[LargeScalar B.ring] DGHom (LargeScalar B.ring) 0 V (chartImage C D B A S S' Y))
    (hb : ∀ x, dgDifferential (LargeScalar B.ring) 0 (b x) = 0)
    (U : EtaleChart (familySpace D B.test))
    (H : EtaleRingedMapSource O (projection (coefficientToBase D B A) U))
    (E : ComparisonData C D B A S S' Q F V Y c τ b)

local notation "g₀" => coefficientToBase D B A
local notation "P₀" => Q.module (coefficientSourceMap D B A)
local notation "R₀" => C.chart _ U
local notation "R₁" => C.chart _ (chart g₀ U)
local notation "V₀" => applied (chartModuleRestriction R₀) V
local notation "Y₁" => applied (D := EtaleModules O (EtaleChart.scheme (chart g₀ U)))
  (chartModuleRestriction R₁) Y

private def augmentationOn : applied (etaleModulePullback H) V₀ ⟶ Y₁ :=
  (complexPullIso g₀ C R₀ R₁ H P₀ V).hom ≫
    ((chartModuleRestriction R₁).mapHomologicalComplex (.up ℤ)).map
      (eqToHom (F.object_eq V).symm ≫ closedCochainMap S' c E.closed)

private theorem augmentationOn_quasiIso :
    QuasiIso (augmentationOn C D B A S S' Q F V Y c τ b U H E) := by
  have h := E.resolves
  have h' : QuasiIso (eqToHom (F.object_eq V).symm ≫ closedCochainMap S' c E.closed) := by
    infer_instance
  unfold augmentationOn
  let e := complexPullIso g₀ C R₀ R₁ H P₀ V
  have he : QuasiIso e.hom := by infer_instance
  apply (quasiIso_iff_comp_left e.hom _).2
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    (eqToHom (F.object_eq V).symm ≫ closedCochainMap S' c E.closed) (chartModuleRestriction R₁)

private def scalarOn (x : A) : Cochain Y₁ Y₁ 0 :=
  (τ x : Cochain Y Y 0).map (chartModuleRestriction R₁)

include E in
private theorem scalarOn_apply (x : A) (p : ℤ) (W : (chart g₀ U).scheme.Etale)
    (s : ((Y₁).X p).val.obj (op W)) :
    ((((scalarOn C D B A S' Y τ U x).v p p (add_zero p)).val.app (op W)).hom s) =
      scalar (chartStructuralMap (coefficientProjection D B A) (chart g₀ U)) W
        (ULift.up x) • s := by
  rw [scalarOn, Cochain.map_v]
  refine (E.scalars x p ((R₁).reindex.obj W) s).trans ?_
  exact congrArg (fun z => z • (show (Y.X p).val.obj (op ((R₁).reindex.obj W)) from s))
    (scalar_reindex (π := coefficientProjection D B A) R₁ W (ULift.up x)).symm

private theorem augmentation_formula (x : raised A) :
    letI := linear O (chartStructuralMap (affineProperProjection D B) U)
    ((restricted R₀ S b x : Cochain V₀ _ 0).comp
      (Cochain.ofHom (complexDirect g₀ C R₀ R₁ H Y).hom) (add_zero 0)) =
    DGCochainAdjunction.equiv (etaleAdj H) V₀ Y₁ 0
      ((Cochain.ofHom (augmentationOn C D B A S S' Q F V Y c τ b U H E)).comp
        (scalarOn C D B A S' Y τ U x.down) (add_zero 0)) := by
  let lin := S.linear
  let lin' := S'.linear
  let ln := linear O (chartStructuralMap (affineProperProjection D B) U)
  let h := closedCochainMap S' c E.closed
  have hc : (Cochain.ofHom h : DGHom (LargeScalar B.ring) 0 (F.functor.obj V) Y) = c :=
    Cocycle.cochain_ofHom_homOf_eq_coe (Cocycle.mk c 1 (by omega)
      ((dgDifferential_linearHomComplex _ 0 _).symm.trans ((mem_dgCycles _).1 E.closed)))
  rw [restricted_apply, E.normalized]
  let a := adjust (LargeScalar B.ring) (F.object_eq V) Y 0
    (dgComp (LargeScalar B.ring) c (τ x.down) (add_zero 0))
  refine (complex_square g₀ C R₀ R₁ H P₀ (V := V) (Y := Y) a).trans ?_
  apply congrArg (DGCochainAdjunction.equiv (etaleAdj H) V₀ Y₁ 0)
  have ha : a = (Cochain.ofHom (eqToHom (F.object_eq V).symm ≫ h)).comp
      (τ x.down : Cochain Y Y 0) (add_zero 0) := by
    unfold a
    rw [← hc]
    exact adjust_ofHom _ h _
  rw [ha, Cochain.map_comp, Cochain.map_ofHom, augmentationOn, Cochain.ofHom_comp]
  exact (Cochain.comp_assoc _ _ _ (add_zero 0) (add_zero 0) (by omega : (0 : ℤ) + 0 + 0 = 0)).symm

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Describing the coefficient family on a scheme

The family with values in the direct image of a resolution is normalized on a single chart
by the adjunction on small étale sites. Its formula only mentions the original cochain map
from the termwise inverse image and scalar multiplication on the target chart.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.DGSource
open CochainComplex CochainComplex.HomComplex

universe u v w
attribute [local instance] HasDerivedCategory.standard

section Coefficients

variable {k : Type v} [CommRing k] {E : ModuleCat.{v} k}
    {C : Type w} [Category.{v} C] [Abelian C] [Linear k C] {X Y Z : CochainComplex C ℤ}

/- The cochain given by the value of `a` at `x`. -/
def readScalar (a : Scalar.concentrated E ⟶ dgHomComplex k X Y) (x : E) : Cochain X Y 0 :=
  (a.f 0).hom ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv.hom x)

private theorem readScalar_post (b : E →ₗ[k] DGHom k 0 X Y) (hb : ∀ x, dgDifferential k 0 (b x) = 0)
    (f : Y ⟶ Z) (x : E) :
    readScalar (Scalar.fromScalars b hb ≫ post k X f) x =
      (b x : Cochain X Y 0).comp (Cochain.ofHom f) (add_zero 0) := by
  rw [readScalar, HomologicalComplex.comp_f, Scalar.fromScalars,
    HomologicalComplex.mkHomFromSingle_f,
    Category.assoc]
  have h := congrArg (fun g => g.hom x) (HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv_hom_id
  change dgComp k (b (((HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv ≫
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).hom).hom x))
      (Cochain.ofHom f : DGHom k 0 Y Z) (add_zero 0) = _
  rw [h, dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
  rfl

end Coefficients

section Scheme

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    {X X' : Scheme.{u}} {g : X' ⟶ X} (H : EtaleRingedMapSource O g)
    {k : CommRingCat.{u}} (A : CommAlgCat.{u} k) (s : X ⟶ Spec k) (s' : X' ⟶ Spec (ordinaryRing A))
    (V : CochainComplex (EtaleModules O X) ℤ) (Y : CochainComplex (EtaleModules O X') ℤ)
    (p : applied (etaleModulePullback H) V ⟶ Y)

/- Multiplication by the scalar `a`, as a cochain of degree `0`. -/
def scaleCochain (a : A) : Cochain Y Y 0 :=
  letI := linear O s'
  (ULift.up a : LargeScalar (ordinaryRing A)) • Cochain.ofHom (𝟙 Y)

private theorem scaleCochain_unique (a : A) (z : Cochain Y Y 0)
    (h : ∀ (i : ℤ) (W : X'.Etale) (x : (Y.X i).val.obj (op W)),
      ((z.v i i (add_zero i)).val.app (op W)).hom x = scalar s' W (ULift.up a) • x) :
    z = scaleCochain A s' Y a := by
  let lin := linear O s'
  refine Cochain.ext _ _ fun i j e => ?_
  have h' : j = i := by omega
  cases h'
  rw [scaleCochain, Cochain.smul_v, Cochain.ofHom_v, HomologicalComplex.id_f]
  apply SheafOfModules.hom_ext
  ext W x
  exact h i W.unop x

/- The chain maps from the scalars `A` to the Hom complex from `V` to the pushforward of `Y`. -/
abbrev FamilyOn := letI := linear O s
  Scalar.concentrated (raised A) ⟶ dgHomComplex (LargeScalar k) V (applied (pushScheme H) Y)

/- `β` sends `x` to the mate of `p` followed by multiplication by `x`. -/
def Normalized (β : FamilyOn H A s V Y) : Prop :=
  letI := linear O s
  ∀ x : raised A, readScalar β x =
    DGCochainAdjunction.equiv (etaleAdj H) V Y 0
      ((Cochain.ofHom p).comp (scaleCochain A s' Y x.down) (add_zero 0))

/- Copowers of `V` by resolutions of the scalars compute the pushforward of `Y` through `β`. -/
def Computes (β : FamilyOn H A s V Y) : Prop :=
  letI := linear O s
  ∀ (K : Cochains (LargeScalar k)) (a : K ⟶ Scalar.concentrated (raised A))
    (Z : CochainComplex (EtaleModules O X) ℤ) (L : Copower K V Z),
    QuasiIso a → K.IsStrictlyLE 0 → (∀ n, Projective (K.X n)) → (∀ n, Small.{u} (K.X n)) →
    QuasiIso (L.descMap (a ≫ β))

end Scheme

section Families

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (A : CommAlgCat.{u} B.ring) (S : ScalarLinearitySource B.ring (affineProperProjection D B))
    (S' : ScalarLinearitySource B.ring (baseCoefficientProjection D B A))
    (Q : PullbackSystem.{u}) (F : RawPullbackDGSource Q (coefficientSourceMap D B A) B.ring
      (affineProperProjection D B) (baseCoefficientProjection D B A) S S')
    (V : geometricDG S) (Y : geometricDG S')
    (c : DGHom (LargeScalar B.ring) 0 (F.functor.obj V) Y)
    (τ : A → DGHom (LargeScalar B.ring) 0 Y Y)
    (b : raised A →ₗ[LargeScalar B.ring] DGHom (LargeScalar B.ring) 0 V (chartImage C D B A S S' Y))
    (hb : ∀ x, dgDifferential (LargeScalar B.ring) 0 (b x) = 0)
    (U : EtaleChart (familySpace D B.test))
    (H : EtaleRingedMapSource O (projection (coefficientToBase D B A) U))
    (E : ComparisonData C D B A S S' Q F V Y c τ b)

local notation "g₀" => coefficientToBase D B A
local notation "R₀" => C.chart _ U
local notation "R₁" => C.chart _ (chart g₀ U)
local notation "V₀" => applied (chartModuleRestriction R₀) V
local notation "Y₁" => applied (D := EtaleModules O (EtaleChart.scheme (chart g₀ U)))
  (chartModuleRestriction R₁) Y

private theorem local_normalized :
    Normalized H A (chartStructuralMap (affineProperProjection D B) U)
    (chartStructuralMap (coefficientProjection D B A) (chart g₀ U)) V₀ Y₁
    (augmentationOn C D B A S S' Q F V Y c τ b U H E) (localFamily g₀ C R₀ R₁ H S Y b hb) := by
  let lin := linear O (chartStructuralMap (affineProperProjection D B) U)
  intro x
  refine (readScalar_post (restricted R₀ S b) (restricted_closed R₀ S b hb)
    (complexDirect g₀ C R₀ R₁ H Y).hom x).trans ?_
  refine (augmentation_formula C D B A S S' Q F V Y c τ b U H E x).trans ?_
  have e := scaleCochain_unique A (chartStructuralMap (coefficientProjection D B A) (chart g₀ U))
    Y₁ x.down (scalarOn C D B A S' Y τ U x.down)
      (scalarOn_apply C D B A S S' Q F V Y c τ b U E x.down)
  rw [e]

end Families

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Reduction of coefficient comparison to one flat affine square

Every complex has a resolution on which the inverse images, on the space and on its charts, are
computed termwise. It transports the given acyclicity to a chart. The target on the base-changed
scheme is a K-injective resolution, and the map on coefficients is given by the inverse-image
adjunction of this square.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.LocalAcyclicity
open MathlibExt.DGSource

universe u
attribute [local instance] HasDerivedCategory.standard

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}

section Affine

variable {k S : CommRingCat.{u}} (A : CommAlgCat.{u} k)
    {X : Scheme.{u}} {g : X ⟶ Spec S} (H : EtaleRingedMapSource O g)
    (d : EtaleDerivedPullbackSource H) (J : AffineEtaleModuleSource O S)
    (s : Spec S ⟶ Spec k) (s' : X ⟶ Spec (ordinaryRing A))
    (V : CochainComplex (EtaleModules O (Spec S)) ℤ)
    (Y : CochainComplex (EtaleModules O X) ℤ)

/- For a cartesian square with flat structure map, a normalized coefficient family computes the
comparison for a perfect `V` with invertible derived counit and a K-injective resolution `Y`. -/
def AffineFormula : Prop :=
  IsPullback g s' s (Spec.map (CommRingCat.ofHom (algebraMap k A))) → Flat s →
  IsAffinePerfect J (DerivedCategory.Q.obj V) →
  IsIso ((etaleDerivedPullbackCounit d).app V) → CochainComplex.IsKInjective Y →
  ∀ (p : applied (etaleModulePullback H) V ⟶ Y) (β : FamilyOn H A s V Y),
    QuasiIso p → Normalized H A s s' V Y p β → Computes H A s V Y β

end Affine

section Resolution

variable [SourceTheory.{u}] {D : ProperSpaceSituation.{u}} {T T' : FamilyTest D} (f : T' ⟶ T)
    (L : EtalePullbackSystem O) (C : ChartRestrictionSystem O) (Q : PullbackSystem.{u})
    (V : CochainComplex (Modules (familySpace D T)) ℤ)

include f in
/- The derived pullback along a family map is a left derived functor of the termwise one. -/
theorem pull_derived : (pull Q (familyMap f)).IsLeftDerivedFunctor (pullCounit Q (familyMap f))
    (HomologicalComplex.quasiIso (Modules (familySpace D T)) (.up ℤ)) := by
  have := (Q.derived (familyMap f)).hasLeftDerived
  unfold pull pullCounit derivedPullback derivedPullbackCounit
  infer_instance

/- `V` has a replacement on which the derived counits of `f` and of its charts are invertible. -/
theorem computing_resolution : ∃ (W : CochainComplex (Modules (familySpace D T)) ℤ) (t : W ⟶ V),
    QuasiIso t ∧ IsIso ((pullCounit Q (familyMap f)).app W) ∧
      ∀ U : EtaleChart (familySpace D T), IsIso ((etaleDerivedPullbackCounit
        (L.derived (projection f U))).app (applied (chartModuleRestriction (C.chart _ U)) W)) := by
  let S := SpaceFamily.spaceTests C (familySpace D T)
  obtain ⟨P, ε, h⟩ := S.resolution
  have := pull_derived f Q
  refine ⟨P.obj V, ε.app V, (h V).1, S.counit_iso _ (SpaceFamily.space_good Q L C f).2
    (pullCounit Q (familyMap f)) _ (h V).2, fun U => ?_⟩
  exact (SpaceFamily.schemeTests O U.scheme).counit_iso _ (SpaceFamily.scheme_good L _)
    (etaleDerivedPullbackCounit (L.derived (projection f U))) _
    (SpaceFamily.good_restrict C U _ (h V).2)

/- If the derived counit is invertible at `V`, so it is at its restriction to a chart. -/
theorem acyclic_on_chart (U : EtaleChart (familySpace D T))
    (h : IsIso ((pullCounit Q (familyMap f)).app V)) :
    IsIso ((etaleDerivedPullbackCounit (L.derived (projection f U))).app
      (applied (chartModuleRestriction (C.chart _ U)) V)) := by
  obtain ⟨W, t, ht, -, ht'⟩ := computing_resolution f L C Q V
  let R := C.chart _ U
  let R' := C.chart _ (chart f U)
  let P := Q.module (familyMap f)
  let H := L.ringed (projection f U)
  have m := extendChart_mono R'
  obtain ⟨add, _⟩ := SliceModuleExtension.exact_left _ (extendAdj R')
  have hi := derived_right (extendAdj R')
  have hp := pullMate_iso f C R R' H P
  have he := pull_derived f Q
  exact on_restriction (D := EtaleModules O (chart f U).scheme) P.functor (etaleModulePullback H)
    (chartModuleRestriction R)
    (chartModuleRestriction R') (asIso (pullMate f C R R' H P)) (pullCounit Q (familyMap f))
    (etaleDerivedPullbackCounit (L.derived (projection f U))) t h (ht' U)

end Resolution

section Spectrum

variable [SourceTheory.{u}] (L : EtalePullbackSystem O) (C : ChartRestrictionSystem O)
    (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (A : CommAlgCat.{u} B.ring) (S : ScalarLinearitySource B.ring (affineProperProjection D B))
    (S' : ScalarLinearitySource B.ring (baseCoefficientProjection D B A))
    (Q : PullbackSystem.{u}) (F : RawPullbackDGSource Q (coefficientSourceMap D B A) B.ring
      (affineProperProjection D B) (baseCoefficientProjection D B A) S S')
    (V : geometricDG S) (Y : geometricDG S')
    (c : DGHom (LargeScalar B.ring) 0 (F.functor.obj V) Y)
    (τ : A → DGHom (LargeScalar B.ring) 0 Y Y)
    (b : raised A →ₗ[LargeScalar B.ring] DGHom (LargeScalar B.ring) 0 V (chartImage C D B A S S' Y))
    (hb : ∀ x, dgDifferential (LargeScalar B.ring) 0 (b x) = 0)
    (E : ComparisonData C D B A S S' Q F V Y c τ b)
    {R : CommRingCat.{u}} (J : AffineEtaleModuleSource O R)
    (f : represented.obj (Spec R) ⟶ (familySpace D B.test).sheaf) (hf : IsRepresentablyEtale f)

local notation "g₀" => coefficientToBase D B A
local notation "U₀" => AffineSourceChart.chart (spectrum R f hf)
local notation "U₁" => chart g₀ U₀
local notation "V₀" => applied (D := EtaleModules O (EtaleChart.scheme U₀))
  (chartModuleRestriction (C.chart _ U₀)) V
local notation "Y₁" => applied (D := EtaleModules O (EtaleChart.scheme U₁))
  (chartModuleRestriction (C.chart _ U₁)) Y

include E in
/- The affine formula on a spectrum chart gives `OnChart` for the perfect `V`. -/
theorem on_spectrum (hV : IsAffinePerfect J (DerivedCategory.Q.obj V₀))
    (hs : AffineFormula A (L.ringed (projection g₀ U₀)) (L.derived (projection g₀ U₀)) J
      (chartStructuralMap (affineProperProjection D B) U₀)
      (chartStructuralMap (coefficientProjection D B A) U₁) V₀ Y₁) :
    OnChart C D B A S S' V Y b hb U₀ (L.ringed (projection g₀ U₀)) := by
  let H := L.ringed (projection g₀ U₀)
  have h := E.injective
  exact hs (coefficientSquare D B A U₀) (baseFlat D B U₀) hV
    (acyclic_on_chart g₀ L C Q V U₀ E.acyclic)
    (restrict_injective (C.chart _ U₁) Y) _ _
    (augmentationOn_quasiIso C D B A S S' Q F V Y c τ b U₀ H E)
    (local_normalized C D B A S S' Q F V Y c τ b hb U₀ H E)

end Spectrum

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end
