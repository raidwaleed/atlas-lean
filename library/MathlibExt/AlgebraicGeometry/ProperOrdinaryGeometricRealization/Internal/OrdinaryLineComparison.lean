/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.RingTheory.Finiteness.Cardinality
public import MathlibExt.AlgebraicGeometry.AffineEtaleModuleUnit
public import MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.BoundedFiltration
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCopowerInvariance
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.FixedDirectImage
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.ModulePointInjectives
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryChartComparison
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryEtaleCells
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SectionRelations
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConeBoundary

/-!
# The coefficient unit comparison on the structure sheaf

The comparison for a single copy of the structure sheaf, its exactness and retracts, and the strict
affine presentations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## The rank-one module and the identity test of an affine scheme

The small étale module associated to the coordinate ring of an affine scheme is the structure
sheaf (`AffineEtaleModuleUnit.unitIso`). This file fixes notation for that module and for the
terminal étale test, builds a section of a presheaf of modules from its value at a terminal
object, and records when inverse image sends the structure sheaf to the structure sheaf.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open scoped AlgebraicGeometry

universe u

section Zariski

private theorem final_of_top {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    (T : C) (ht : IsTerminal T) (hf : IsTerminal (F.obj T)) : F.Final := by
  let G := Functor.fromPUnit.{0} T
  have hG : G.Final := Functor.final_fromPUnit_of_isTerminal ht
  have hF : (Functor.fromPUnit.{0} (F.obj T)).Final := Functor.final_fromPUnit_of_isTerminal hf
  have hc : (G ⋙ F).Final :=
    Functor.final_of_natIso (F := Functor.fromPUnit (F.obj T))
      (by exact NatIso.ofComponents (fun _ => Iso.refl _) (by intro i j f; simp [G]))
  exact Functor.final_of_final_comp G F

/- The pullback of the unit module along a final functor is the unit module. -/
def unitIsoOfFinal {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {G : C ⥤ D} [G.IsContinuous J K] [G.Final]
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] :
    (SheafOfModules.pullback.{u} φ).obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R :=
  asIso (SheafOfModules.pullbackObjUnitToUnit φ)

end Zariski

section Etale

/- The ring `S`, as a module over itself. -/
abbrev rankOne (S : CommRingCat.{u}) := ModuleCat.of S S
/- The identity of `Spec S`, as an étale scheme. -/
abbrev identityTest (S : CommRingCat.{u}) : (Spec S).Etale := Scheme.Etale.mk (𝟙 (Spec S))

/- The structure map of `U`, as a map to the identity of `X`. -/
def toIdentity {X : Scheme.{u}} (U : X.Etale) : U ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk U.hom (Category.comp_id _)

/- The sections given by an element over a terminal object. -/
def fromTop {C : Type*} [Category.{u} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{u} R) {T : C} (b : ∀ U, U ⟶ T)
    (e : ∀ {U V} (f : U ⟶ V), f ≫ b V = b U) (x : M.obj (op T)) : M.sections :=
  PresheafOfModules.sectionsMk (M := M) (fun U => (M.map (b U.unop).op).hom x) (by
    intro U V f
    have he : (b U.unop).op ≫ f = (b V.unop).op := Quiver.Hom.unop_inj (e f.unop)
    exact (M.map_comp_apply _ f x).symm.trans (M.congr_map_apply he x))

end Etale

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Transport of the scalar comparison on a small étale site

The map out of the coefficient copower may be tested after replacing its source by a
quasi-isomorphic complex. The scalar formula is natural in this source and in the target
of the augmentation. Homotopic changes of the latter map give the same test.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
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

private theorem read_pre (a : Scalar.concentrated E ⟶ dgHomComplex k Y Z) (f : X ⟶ Y) (x : E) :
    readScalar (a ≫ preMap k f Z) x =
      (Cochain.ofHom f).comp (readScalar a x) (zero_add 0) := by
  rw [readScalar, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    preMap_apply, dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
  rfl

private theorem read_post (a : Scalar.concentrated E ⟶ dgHomComplex k X Y) (f : Y ⟶ Z) (x : E) :
    readScalar (a ≫ post k X f) x =
      (readScalar a x).comp (Cochain.ofHom f) (add_zero 0) := by
  change dgComp k (X := X) (Y := Y) (Z := Z) (p := 0) (q := 0)
    (readScalar a x) (Cochain.ofHom f) (add_zero 0) = _
  rw [dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]

private theorem read_ext {a b : Scalar.concentrated E ⟶ dgHomComplex k X Y}
    (h : ∀ x : E, readScalar a x = readScalar b x) : a = b := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases e : i = 0
  · subst i
    rw [← cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv]
    ext x
    exact h x
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ e).eq_of_src _ _

end Coefficients

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    {X X' : Scheme.{u}} {g : X' ⟶ X} (H : EtaleRingedMapSource O g)
    {k : CommRingCat.{u}} (A : CommAlgCat.{u} k) (s : X ⟶ Spec k) (s' : X' ⟶ Spec (ordinaryRing A))
    {V W : CochainComplex (EtaleModules O X) ℤ} {Y Y' : CochainComplex (EtaleModules O X') ℤ}
    (p : applied (etaleModulePullback H) V ⟶ Y) (β : FamilyOn H A s V Y)

private def before (f : W ⟶ V) : FamilyOn H A s W Y :=
  letI := linear O s
  β ≫ preMap (LargeScalar k) f _

private def after (t : Y ⟶ Y') : FamilyOn H A s V Y' :=
  letI := linear O s
  β ≫ post (LargeScalar k) V (((pushScheme H).mapHomologicalComplex (.up ℤ)).map t)

private theorem normalized_unique {γ : FamilyOn H A s V Y}
    (hβ : Normalized H A s s' V Y p β) (hγ : Normalized H A s s' V Y p γ) : β = γ := by
  let lin := linear O s
  exact read_ext fun x => (hβ x).trans (hγ x).symm

private theorem normalized_before (h : Normalized H A s s' V Y p β) (f : W ⟶ V) :
    Normalized H A s s' W Y (((etaleModulePullback H).mapHomologicalComplex (.up ℤ)).map f ≫ p)
      (before H A s β f) := by
  let lin := linear O s
  intro x
  rw [before, read_pre, h x, ← equiv_pre, Cochain.map_ofHom, Cochain.ofHom_comp,
    Cochain.comp_assoc _ _ _ (add_zero 0) (add_zero 0) (by omega : (0 : ℤ) + 0 + 0 = 0)]

private theorem normalized_after (h : Normalized H A s s' V Y p β) (t : Y ⟶ Y') :
    Normalized H A s s' V Y' (p ≫ t) (after H A s β t) := by
  let lin := linear O s
  let lin' := linear O s'
  intro x
  rw [after, read_post, h x, ← Cochain.map_ofHom, ← equiv_post, Cochain.ofHom_comp]
  apply congrArg (DGCochainAdjunction.equiv (etaleAdj H) V Y' 0)
  rw [scaleCochain, scaleCochain, Cochain.comp_smul, Cochain.smul_comp, Cochain.comp_smul,
    Cochain.comp_id, Cochain.comp_id]

private theorem computes_before (f : W ⟶ V) [QuasiIso f] :
    Computes H A s W Y (before H A s β f) ↔ Computes H A s V Y β := by
  let lin := linear O s
  have hd := ModulePoint.injectives_detect (etaleStructureRing O X)
    (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X)
  have : Small.{u} (LargeScalar k) := small_ulift _
  constructor
  · intro he K a Z L ha hle hp hs
    have := isKProjective_of_projective K 0
    obtain ⟨Z', ⟨L'⟩⟩ := Copower.exists_of_small K hs W
    apply (L'.quasiIso_desc_iff L f hd (a ≫ β)).1
    rw [Category.assoc]
    exact he K a Z' L' ha hle hp hs
  · intro he K a Z L ha hle hp hs
    have := isKProjective_of_projective K 0
    obtain ⟨Z', ⟨L'⟩⟩ := Copower.exists_of_small K hs V
    rw [before, ← Category.assoc]
    exact (L.quasiIso_desc_iff L' f hd (a ≫ β)).2 (he K a Z' L' ha hle hp hs)

private theorem computes_after_iff {t t' : Y ⟶ Y'} (h : Homotopy t t') :
    Computes H A s V Y' (after H A s β t) ↔ Computes H A s V Y' (after H A s β t') := by
  let lin := linear O s
  unfold Computes after
  refine forall_congr' fun K => forall_congr' fun a => forall_congr' fun Z => forall_congr' fun
    L => ?_
  rw [← Category.assoc, ← Category.assoc, ← post_desc, ← post_desc]
  have e := ((pushScheme H).mapHomotopy h).compLeft (L.descMap (a ≫ β))
  simp only [← DerivedCategory.isIso_Q_map_iff_quasiIso, DerivedCategory.Q_map_eq_of_homotopy _ e]

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## The scalar family of the scheme adjunction unit

For a commuting square over `Spec A → Spec k`, the unit followed by the action of each
coefficient is linear in the coefficient over `k`. This defines the normalized family before
replacing the inverse image by a K-injective complex.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.DGSource
open CochainComplex CochainComplex.HomComplex
open scoped AlgebraicGeometry

universe u

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    {X X' : Scheme.{u}} {g : X' ⟶ X} (H : EtaleRingedMapSource O g)
    {k : CommRingCat.{u}} (A : CommAlgCat.{u} k) (s : X ⟶ Spec k) (s' : X' ⟶ Spec (ordinaryRing A))
    (sq : g ≫ s = s' ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (V : CochainComplex (EtaleModules O X) ℤ) (Y : CochainComplex (EtaleModules O X') ℤ)
    (t : applied (etaleModulePullback H) V ⟶ Y)

include sq in
/- The ring map of `H` carries the scalar `r` to its image in `A`. -/
theorem scalar_square (W : X.Etale) (r : LargeScalar k) :
    letI := H.continuous
    (H.ringMap.hom.app (op W)).hom (scalar s W r) =
      scalar s' ((etaleBaseChange g).obj W) (ULift.up (algebraMap k A r.down)) := by
  let f : k ⟶ ordinaryRing A := CommRingCat.ofHom (algebraMap k A)
  let a := pullback.fst W.hom g
  let b := pullback.snd W.hom g
  have e : a ≫ W.hom ≫ s = (b ≫ s') ≫ Spec.map f := by
    rw [← Category.assoc, pullback.condition, Category.assoc, sq, Category.assoc]
  have e' : (Scheme.ΓSpecIso k).inv ≫ (W.hom ≫ s).appTop ≫ a.appTop =
      f ≫ (Scheme.ΓSpecIso (ordinaryRing A)).inv ≫ (b ≫ s').appTop := by
    rw [← Scheme.Hom.comp_appTop, e, Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rw [H.ringMap_eq]
  exact congrArg (fun l => l.hom r.down) e'

/- The mate of `t` followed by multiplication by `x`. -/
def scalarMate (x : raised A) : Cochain V (applied (pushScheme H) Y) 0 :=
  DGCochainAdjunction.equiv (etaleAdj H) V Y 0
    ((Cochain.ofHom t).comp (scaleCochain A s' Y x.down) (add_zero 0))

/- On sections, `scalarMate` is the adjunct of `t` multiplied by the scalar `x`. -/
theorem scalarMate_apply (x : raised A) (i : ℤ) (W : X.Etale) (v : (V.X i).val.obj (op W)) :
    (((scalarMate H A s' V Y t x).v i i (add_zero i)).val.app (op W)).hom v =
      scalar s' ((etaleBaseChange g).obj W) (ULift.up x.down) •
        (show (Y.X i).val.obj (op ((etaleBaseChange g).obj W)) from
          ((((etaleAdj H).homEquiv _ _ (t.f i)).val.app (op W)).hom v)) := by
  let lin := linear O s'
  rw [scalarMate, equiv_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v, scaleCochain,
    Cochain.smul_v, Cochain.ofHom_v, HomologicalComplex.id_f,
    Adjunction.homEquiv_naturality_right]
  rfl

/- The maps `scalarMate H A s' V Y t`, as a linear map. -/
def scalarLinear : letI := linear O s
    raised A →ₗ[LargeScalar k] DGHom (LargeScalar k) 0 V (applied (pushScheme H) Y) := by
  letI := linear O s
  refine { toFun := scalarMate H A s' V Y t, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    refine Cochain.ext _ _ fun i j e => ?_
    have h : i = j := by omega
    cases h
    rw [Cochain.add_v]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    rintro ⟨W⟩
    ext v
    refine (scalarMate_apply H A s' V Y t _ i W v).trans ?_
    rw [show (ULift.up (x + y).down : LargeScalar (ordinaryRing A)) =
      ULift.up x.down + ULift.up y.down by rfl, map_add, add_smul]
    exact congrArg₂ (· + ·) (scalarMate_apply H A s' V Y t x i W v).symm
      (scalarMate_apply H A s' V Y t y i W v).symm
  · intro r x
    refine Cochain.ext _ _ fun i j e => ?_
    have h : i = j := by omega
    cases h
    rw [Cochain.smul_v]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    rintro ⟨W⟩
    ext v
    refine (scalarMate_apply H A s' V Y t _ i W v).trans ?_
    have he : (ULift.up (r • x).down : LargeScalar (ordinaryRing A)) =
        ULift.up (algebraMap k A r.down) * ULift.up x.down :=
      congrArg ULift.up (Algebra.smul_def r.down x.down)
    let := H.continuous
    rw [he, map_mul, mul_smul, ← scalar_square H A s s' sq]
    exact congrArg (fun z : (Y.X i).val.obj (op ((etaleBaseChange g).obj W)) =>
      (H.ringMap.hom.app (op W)).hom (scalar s W r) • z)
      (scalarMate_apply H A s' V Y t x i W v).symm

/- The morphisms `scalarLinear H A s s' sq V Y t x` are closed. -/
theorem scalarLinear_closed (x : raised A) : letI := linear O s
    dgDifferential (LargeScalar k) 0 (scalarLinear H A s s' sq V Y t x) = 0 := by
  let lin := linear O s
  let lin' := linear O s'
  rw [dgDifferential_linearHomComplex]
  change δ 0 1 (scalarMate H A s' V Y t x) = 0
  erw [scalarMate, equiv_d, scaleCochain, Cochain.comp_smul, Cochain.comp_id, δ_smul, δ_ofHom,
    smul_zero, map_zero]

/- The family of the maps `scalarMate H A s' V Y t`. -/
def canonical : FamilyOn H A s V Y :=
  letI := linear O s
  Scalar.fromScalars (scalarLinear H A s s' sq V Y t) (scalarLinear_closed H A s s' sq V Y t)

private theorem canonical_normalized : Normalized H A s s' V Y t (canonical H A s s' sq V Y t) := by
  let lin := linear O s
  intro x
  rw [canonical, readScalar, Scalar.fromScalars, HomologicalComplex.mkHomFromSingle_f]
  have e := congrArg (fun f => f.hom x)
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (raised A)).inv_hom_id
  change scalarLinear H A s s' sq V Y t
    (((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (raised A)).inv ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (raised A)).hom).hom x) = _
  rw [e]
  rfl

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Comparing the scheme projection with the strict affine presentation

Replace a derived isomorphism by a roof through one bounded-above cell complex. Its two
pullback arrows remain quasi-isomorphisms whenever the objects at the ends compute the
respective inverse images. The same K-injective complex may be used on both sides, and
homotopy invariance compares the two coefficient maps.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open CochainComplex

universe u v
attribute [local instance] HasDerivedCategory.standard

section Resolutions

variable {C : Type*} [Category* C] [Abelian C] {U V Y : CochainComplex C ℤ}

private theorem compare_resolutions (i : U ⟶ V) (p : U ⟶ Y) [QuasiIso i] [QuasiIso p]
    [Y.IsKInjective] : ∃ t : V ⟶ Y, QuasiIso t ∧ Nonempty (Homotopy (i ≫ t) p) := by
  let F := HomotopyCategory.quotient C (.up ℤ)
  have hi : IsIso (DerivedCategory.Qh.map (F.map i)) := by
    rw [← Functor.comp_map]
    exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso C) i).2 inferInstance
  obtain ⟨t, ht⟩ := (IsKInjective.Qh_map_bijective (F.obj V) Y).2
    (inv (DerivedCategory.Qh.map (F.map i)) ≫ DerivedCategory.Qh.map (F.map p))
  obtain ⟨t, rfl⟩ := F.map_surjective t
  have e : F.map (i ≫ t) = F.map p := by
    apply (IsKInjective.Qh_map_bijective (F.obj U) Y).1
    rw [F.map_comp, Functor.map_comp, ht, IsIso.hom_inv_id_assoc]
  let h := HomotopyCategory.homotopyOfEq _ _ e
  refine ⟨t, (quasiIso_iff_comp_left i t).1 ?_, ⟨h⟩⟩
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, DerivedCategory.Q_map_eq_of_homotopy _ h]
  infer_instance

end Resolutions

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    {X X' : Scheme.{u}} {g : X' ⟶ X} (H : EtaleRingedMapSource O g)
    (d : EtaleDerivedPullbackSource H)
    {k : CommRingCat.{u}} (A : CommAlgCat.{u} k) (s : X ⟶ Spec k) (s' : X' ⟶ Spec (ordinaryRing A))
    (sq : g ≫ s = s' ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))
    {V W T : CochainComplex (EtaleModules O X) ℤ} {Y : CochainComplex (EtaleModules O X') ℤ}

/- The pullback of complexes of étale modules along `H`. -/
abbrev inverseComplex := (etaleModulePullback H).mapHomologicalComplex (.up ℤ)

private theorem pull_quasiIso (f : W ⟶ V) [QuasiIso f] (hw : Cellular (etaleStructureRing O X) W)
    (hv : IsIso ((etaleDerivedPullbackCounit d).app V)) : QuasiIso ((inverseComplex H).map f) := by
  have := computed_on_cells H d W hw
  have h := (etaleDerivedPullbackCounit d).naturality f
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  change IsIso ((etalePullbackBeforeDeriving H).map f)
  have hi : IsIso ((DerivedCategory.Q ⋙ etaleDerivedPullback d).map f) :=
    (etaleDerivedPullback d).map_isIso (DerivedCategory.Q.map f)
  exact IsIso.of_isIso_fac_left h.symm

private theorem cell_roof (e : DerivedCategory.Q.obj V ≅ DerivedCategory.Q.obj T)
    (n : ℤ) (ht : T.IsStrictlyLE n) :
    ∃ (W : CochainComplex (EtaleModules O X) ℤ) (f : W ⟶ V) (b : W ⟶ T),
      QuasiIso f ∧ QuasiIso b ∧ Cellular (etaleStructureRing O X) W := by
  obtain ⟨U, f, hf, b, he⟩ := DerivedCategory.right_fac e.hom
  have hb : DerivedCategory.Q.map b = DerivedCategory.Q.map f ≫ e.hom := by
    rw [he, IsIso.hom_inv_id_assoc]
  have hi : IsIso (DerivedCategory.Q.map b) := by rw [hb]; infer_instance
  have hf' := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).1 hf
  have hb' := (DerivedCategory.isIso_Q_map_iff_quasiIso _ b).1 hi
  have hU : U.IsLE n := (DerivedCategory.isLE_Q_obj_iff _ _).1
    ⟨T, asIso (DerivedCategory.Q.map b), ht⟩
  obtain ⟨W, a, ha, hle, hw⟩ := SheafCells.resolve _ _
    (smallTest_detects _)
    (U.truncLE n) n
  let m := a ≫ U.ιTruncLE n
  have hm : QuasiIso m := by unfold m; infer_instance
  exact ⟨W, m ≫ f, m ≫ b, inferInstance, inferInstance, ⟨n, hle⟩,
    fun i => freeSum_of_sum _ _ (hw i)⟩

include sq in
private theorem computes_homotopic {p q : (inverseComplex H).obj V ⟶ Y}
    {β γ : FamilyOn H A s V Y} (hβ : Normalized H A s s' V Y p β)
    (hγ : Normalized H A s s' V Y q γ) (h : Homotopy p q) :
    Computes H A s V Y β ↔ Computes H A s V Y γ := by
  let a := canonical H A s s' sq V ((inverseComplex H).obj V) (𝟙 _)
  have ha : Normalized H A s s' V _ (𝟙 _) a := canonical_normalized H A s s' sq V _ _
  have hb := normalized_after H A s s' _ a ha p
  have hc := normalized_after H A s s' _ a ha q
  rw [Category.id_comp] at hb hc
  rw [normalized_unique H A s s' p β hβ hb, normalized_unique H A s s' q γ hγ hc]
  exact computes_after_iff H A s a h

private theorem computes_after_quasiIso {Y' : CochainComplex (EtaleModules O X') ℤ}
    {β : FamilyOn H A s V Y} (h : Computes H A s V Y β) (t : Y ⟶ Y')
    (ht : QuasiIso (((pushScheme H).mapHomologicalComplex (.up ℤ)).map t)) :
    Computes H A s V Y' (after H A s β t) := by
  let lin := linear O s
  intro K a Z L ha hle hp hs
  rw [after, ← Category.assoc, ← post_desc]
  have := h K a Z L ha hle hp hs
  infer_instance

/- The canonical family computes the pullback of `T`. -/
def UnitComputes (T : CochainComplex (EtaleModules O X) ℤ) : Prop :=
  Computes H A s T ((inverseComplex H).obj T) (canonical H A s s' sq T _ (𝟙 _))

/- Quasi-isomorphisms from the pullback of `T` to `Y` remain so after pushforward. -/
def PushResolves (T : CochainComplex (EtaleModules O X) ℤ)
    (Y : CochainComplex (EtaleModules O X') ℤ) : Prop :=
  ∀ (t : (inverseComplex H).obj T ⟶ Y), QuasiIso t →
    QuasiIso (((pushScheme H).mapHomologicalComplex (.up ℤ)).map t)

private theorem computes_of_strict (e : DerivedCategory.Q.obj V ≅ DerivedCategory.Q.obj T)
    (n : ℤ) (ht : T.IsStrictlyLE n) (hV : IsIso ((etaleDerivedPullbackCounit d).app V))
    (hT : IsIso ((etaleDerivedPullbackCounit d).app T)) (hY : Y.IsKInjective)
    (hU : UnitComputes H A s s' sq T) (hP : PushResolves H T Y)
    (p : (inverseComplex H).obj V ⟶ Y) (β : FamilyOn H A s V Y)
    (hp : QuasiIso p) (hβ : Normalized H A s s' V Y p β) : Computes H A s V Y β := by
  obtain ⟨W, f, b, hf, hb, hw⟩ := cell_roof e n ht
  let F := inverseComplex H
  have hi := pull_quasiIso H d f hw hV
  have hi' := pull_quasiIso H d b hw hT
  have hq : QuasiIso (F.map f ≫ p) := by infer_instance
  obtain ⟨t, hT', ⟨h⟩⟩ := compare_resolutions (F.map b) (F.map f ≫ p)
  let a := canonical H A s s' sq T (F.obj T) (𝟙 _)
  have ha := canonical_normalized H A s s' sq T (F.obj T) (𝟙 _)
  have hc := normalized_after H A s s' _ a ha t
  rw [Category.id_comp] at hc
  have hu : Computes H A s T Y (after H A s a t) :=
    computes_after_quasiIso H A s hU t (hP t hT')
  apply (computes_before H A s β f).1
  exact (computes_homotopic H A s s' sq (normalized_before H A s s' t _ hc b)
    (normalized_before H A s s' p β hβ f) h).1 ((computes_before H A s _ b).2 hu)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Strict affine perfect complexes as retracts of finite free complexes

Choose a finite free summand degreewise. Extending the differential by zero on the complement
makes the chosen splittings into cochain maps. The finite free complex is cellular since the
unit sheaf is represented by the identity test.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
open scoped ZeroObject

universe u v
attribute [local instance] HasDerivedCategory.standard

section Retracts

variable {C : Type*} [Category* C] [Abelian C]
    (T : CochainComplex C ℤ) (V : ℤ → C) (r : ∀ i, Retract (T.X i) (V i))

/- The complex on the `V i` obtained from `T` through the retracts `r i`. -/
def padded : CochainComplex C ℤ where
  X := V
  d i j := (r i).r ≫ T.d i j ≫ (r j).i
  shape i j h := by rw [T.shape i j h, zero_comp, comp_zero]
  d_comp_d' i j k _ _ := by
    rw [Category.assoc, Category.assoc, Retract.retract_assoc, T.d_comp_d_assoc, zero_comp,
      comp_zero]

/- `T` is a retract of the padded complex. -/
def padRetract : Retract T (padded T V r) where
  i := { f := fun i => (r i).i, comm' := by intro i j _; exact (r i).retract_assoc _ }
  r := { f := fun i => (r i).r, comm' := by
           intro i j _
           change _ = ((r i).r ≫ T.d i j ≫ (r j).i) ≫ (r j).r
           rw [Category.assoc, Category.assoc, Retract.retract, Category.comp_id] }
  retract := HomologicalComplex.hom_ext _ _ fun i => (r i).retract

/- A natural map that is invertible at `Y` is so at a retract `X` of `Y`. -/
theorem retract_iso {A B : Type*} [Category* A] [Category* B] {X Y : A}
    (r : Retract X Y) {F G : A ⥤ B} (a : F ⟶ G) (h : IsIso (a.app Y)) : IsIso (a.app X) := by
  refine ⟨G.map r.i ≫ inv (a.app Y) ≫ F.map r.r, ?_, ?_⟩
  · rw [← Category.assoc, ← a.naturality, Category.assoc, IsIso.hom_inv_id_assoc,
      ← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id]
  · rw [Category.assoc, Category.assoc, a.naturality, IsIso.inv_hom_id_assoc,
      ← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id]

end Retracts

section Line

variable {S : CommRingCat.{u}} {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    (J : AffineEtaleModuleSource O S)

/- Two maps to the identity étale scheme over `X` are equal. -/
theorem toIdentity_eq {X : Scheme.{u}} {U : X.Etale} (f g : U ⟶ Scheme.Etale.mk (𝟙 X)) : f = g := by
  apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
  have h : f.left ≫ 𝟙 _ = U.hom := MorphismProperty.Over.w f
  have h' : g.left ≫ 𝟙 _ = U.hom := MorphismProperty.Over.w g
  rw [Category.comp_id] at h h'
  exact h.trans h'.symm

/- Maps from the unit module are the global sections. -/
def unitSections {X : Scheme.{u}} (R : Sheaf X.smallEtaleTopology RingCat.{u})
    (M : SheafOfModules.{u} R) : (SheafOfModules.unit R ⟶ M) ≃ M.val.obj (op (Scheme.Etale.mk
      (𝟙 X))) :=
  let T := Scheme.Etale.mk (𝟙 X)
  M.unitHomEquiv.trans
    { toFun := fun t => t.val (op T)
      invFun := fromTop M.val (T := T) toIdentity (fun _ => toIdentity_eq _ _)
      left_inv := fun t => PresheafOfModules.sections_ext _ _ (fun U => t.property
        (toIdentity U.unop).op)
      right_inv := fun t => by
        change (M.val.map (toIdentity T).op).hom t = t
        rw [toIdentity_eq (toIdentity T) (𝟙 _), op_id, M.val.map_id]
        rfl }

/- The unit module is the free cell on the identity of `X`. -/
def unitCell {X : Scheme.{u}} (R : Sheaf X.smallEtaleTopology RingCat.{u}) :
    SheafOfModules.unit R ≅ cell R (Scheme.Etale.mk (𝟙 X)) := by
  let T := Scheme.Etale.mk (𝟙 X)
  refine isoOfEquiv (fun M => (unitSections R M).trans (sections R T M).symm) ?_
  intro M N f g
  apply (sections R T N).injective
  rw [sections_post, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

/- The module associated to `S` is the free cell on the identity of `Spec S`. -/
def lineCell : J.functor.obj (rankOne S) ≅ cell (etaleStructureRing O (Spec S)) (identityTest S) :=
  AffineEtaleModuleUnit.unitIso J ≪≫ unitCell _

/- The sum of `n` copies of the free cell on the identity of `Spec S`. -/
abbrev freeLine (R : Sheaf (Spec S).smallEtaleTopology RingCat.{u}) (n : ℕ) :=
  ∐ fun _ : Fin n => cell R (identityTest S)

attribute [local instance] Abelian.hasFiniteBiproducts

private def finiteFree (n : ℕ) : J.functor.obj (ModuleCat.of S (Fin n → S)) ≅
    freeLine (etaleStructureRing O (Spec S)) n :=
  letI : HasColimitsOfShape (Discrete (Fin n)) (EtaleModules O (Spec S)) :=
    @HasFiniteColimits.out _ _ (by infer_instance) _ _ _
  let X := fun _ : Fin n => rankOne S
  J.functor.mapIso ((ModuleCat.piIsoPi X).symm ≪≫ (biproduct.isoProduct X).symm ≪≫
    biproduct.isoCoproduct X) ≪≫ PreservesCoproduct.iso J.functor X ≪≫
      Sigma.mapIso (fun _ : Fin n => lineCell J)

/- The module associated to a finite projective `M` is a retract of a finite free one. -/
theorem term_retract (M : ModuleCat.{u} S) [Module.Finite S M] [Module.Projective S M] :
    ∃ n : ℕ, Nonempty (Retract (J.functor.obj M) (freeLine (etaleStructureRing O (Spec S)) n)) := by
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin' S M
  let b : ModuleCat.of S (Fin n → S) ⟶ M := ModuleCat.ofHom a
  have hb : Epi b := (ModuleCat.epi_iff_surjective _).2 ha
  have hp : Projective M := ModuleCat.projective_of_categoryTheory_projective M
  let r : Retract M (ModuleCat.of S (Fin n → S)) :=
    ⟨Projective.factorThru (𝟙 M) b, b, Projective.factorThru_comp _ _⟩
  exact ⟨n, ⟨(r.map J.functor).trans (Retract.ofIso (finiteFree J n))⟩⟩

private theorem freeLine_cells (R : Sheaf (Spec S).smallEtaleTopology RingCat.{u}) (n : ℕ) :
    FreeSum R (freeLine R n) := by
  let I := ULift.{u} (Fin n)
  let e := (Equiv.ulift : I ≃ Fin n).symm
  exact Or.inr ⟨I, fun _ => identityTest S, ⟨Sigma.reindex e (fun _ => cell R (identityTest S))⟩⟩

private theorem strict_retract (P : StrictPerfectComplex S) :
    ∃ W : CochainComplex (EtaleModules O (Spec S)) ℤ,
      Cellular (etaleStructureRing O (Spec S)) W ∧
        Nonempty (Retract (associatedEtaleComplex J P.complex) W) := by
  let T := associatedEtaleComplex J P.complex
  let R := etaleStructureRing O (Spec S)
  have h (i : ℤ) : ∃ V : EtaleModules O (Spec S), Nonempty (Retract (T.X i) V) ∧
      FreeSum R V ∧ (P.upper < i → IsZero V) := by
    by_cases hi : P.upper < i
    · have hz : IsZero (T.X i) := J.functor.map_isZero (P.outside i (.inr hi))
      exact ⟨_, ⟨Retract.refl _⟩, Or.inl hz, fun _ => hz⟩
    have := P.finite i
    have := P.projective i
    obtain ⟨n, hr⟩ := term_retract J (P.complex.X i)
    exact ⟨_, hr, freeLine_cells R n, fun e => (hi e).elim⟩
  choose V hV using h
  let r (i : ℤ) := Classical.choice (hV i).1
  exact ⟨padded T V r, ⟨⟨P.upper, (CochainComplex.isStrictlyLE_iff _ _).2
    (fun i hi => (hV i).2.2 hi)⟩, fun i => (hV i).2.1⟩, ⟨padRetract T V r⟩⟩

/- The derived pullback counit is an isomorphism at complexes associated to perfect ones. -/
theorem strict_counit {X : Scheme.{u}} {g : X ⟶ Spec S} {H : EtaleRingedMapSource O g}
    (d : EtaleDerivedPullbackSource H) (P : StrictPerfectComplex S) :
    IsIso ((etaleDerivedPullbackCounit d).app (associatedEtaleComplex J P.complex)) := by
  obtain ⟨W, hW, ⟨r⟩⟩ := strict_retract J P
  exact retract_iso r (etaleDerivedPullbackCounit d) (computed_on_cells H d W hW)

end Line

section Reduction

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} {k S : CommRingCat.{u}}
    {X : Scheme.{u}} {g : X ⟶ Spec S} (H : EtaleRingedMapSource O g)
    (d : EtaleDerivedPullbackSource H) (J : AffineEtaleModuleSource O S)
    (A : CommAlgCat.{u} k) (s : Spec S ⟶ Spec k)
    (s' : X ⟶ Spec (MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels.ordinaryRing A))
    (V : CochainComplex (EtaleModules O (Spec S)) ℤ) (Y : CochainComplex (EtaleModules O X) ℤ)

/- For flat base changes, `UnitComputes` holds for complexes associated to perfect complexes. -/
def StrictUnit : Prop :=
  ∀ (sq : IsPullback g s' s (Spec.map (CommRingCat.ofHom (algebraMap k A)))), Flat s →
    ∀ P : StrictPerfectComplex S, Nonempty (DerivedCategory.Q.obj V ≅
      associatedEtaleDerived J P.complex) →
      UnitComputes H A s s' sq.w (associatedEtaleComplex J P.complex)

/- For affine `X` and injective `Y`, `PushResolves` holds for perfect complexes. -/
def StrictPush : Prop :=
  IsAffine X → CochainComplex.IsKInjective Y → ∀ P : StrictPerfectComplex S,
    Nonempty (DerivedCategory.Q.obj V ≅ associatedEtaleDerived J P.complex) →
      PushResolves H (associatedEtaleComplex J P.complex) Y

/- The conditions `StrictUnit` and `StrictPush` imply `AffineFormula`. -/
theorem affine_of_strict (hu : StrictUnit H J A s s' V) (hp : StrictPush H J V Y) :
    AffineFormula A H d J s s' V Y := by
  intro sq hs hV hv hy
  obtain ⟨P, ⟨e⟩⟩ := hV
  have ht : (associatedEtaleComplex J P.complex).IsStrictlyLE P.upper := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi => J.functor.map_isZero (P.outside i (.inr hi))
  exact computes_of_strict H d A s s' sq.w e P.upper ht hv (strict_counit J d P) hy
    (hu sq hs P ⟨e⟩) (hp (IsAffine.of_isPullback sq) hy P ⟨e⟩)

end Reduction

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Extending coefficient families on the small étale site

An embedding of an extended module on every affine test suffices to extend a scalar-linear
family of global sections into any injective sheaf. For a flat structural map, applying this
to ideals shows by Baer's criterion that maps from the unit to an injective sheaf form an
injective module over the lifted base ring.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SectionExtension
open scoped AlgebraicGeometry TensorProduct

universe u

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} {X : Scheme.{u}}
    {k : CommRingCat.{u}} (s : X ⟶ Spec k) {M N : EtaleModules O X}

/- The structure sheaf, as an étale module on `X`. -/
abbrev line (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (X : Scheme.{u}) :=
  SheafOfModules.unit (etaleStructureRing O X)

private def ground (W : X.Etale) : k ⟶ Γ(W.left, ⊤) :=
  (Scheme.ΓSpecIso k).inv ≫ (W.hom ≫ s).appTop

private abbrev valueAt (M : EtaleModules O X) (W : X.Etale) : ModuleCat.{u} Γ(W.left, ⊤) :=
  M.val.obj (op W)

private def valueOne (f : line O X ⟶ M) (W : X.Etale) : valueAt M W :=
  (f.val.app (op W)).hom (show Γ(W.left, ⊤) from 1)

variable {E : Type u} [AddCommGroup E] [Module k E] (a : E → (line O X ⟶ M))

private def EmbedsAt (W : X.Etale) : Prop :=
  letI := (ground s W).hom.toAlgebra
  ∃ l : Γ(W.left, ⊤) ⊗[k] E →ₗ[Γ(W.left, ⊤)] valueAt M W,
    Function.Injective l ∧ ∀ x, l (1 ⊗ₜ[k] x) = valueOne (a x) W

private def GeneratesAt (W : X.Etale) : Prop :=
  letI := (ground s W).hom.toAlgebra
  ∃ l : Γ(W.left, ⊤) ⊗[k] E →ₗ[Γ(W.left, ⊤)] valueAt M W,
    Function.Surjective l ∧ ∀ x, l (1 ⊗ₜ[k] x) = valueOne (a x) W

private theorem lift_sections [Injective N] (h : ∀ W : X.Etale, IsAffine W.left → EmbedsAt s a W)
    (b : E → (line O X ⟶ N)) (hadd : ∀ x y, b (x + y) = b x + b y)
    (hsmul : ∀ (r : k) (x : E), b (r • x) = scale s (ULift.up r) (b x)) :
    ∃ t : M ⟶ N, ∀ x, a x ≫ t = b x := by
  apply SectionExtension.extend _ (Scheme.AffineEtale.Spec X) a b
  intro V z hz
  let W := (Scheme.AffineEtale.Spec X).obj V
  let R := etaleStructureRing O X
  let alg := (ground s W).hom.toAlgebra
  obtain ⟨l, hl, he⟩ := h W (by change IsAffine (Spec V.left.unop); infer_instance)
  let f : (ModuleCat.free (Γ(W.left, ⊤))).obj E ⟶ valueAt M W := (presentation R a).app (op W)
  let g : (ModuleCat.free (Γ(W.left, ⊤))).obj E ⟶ valueAt N W := (presentation R b).app (op W)
  have hb (x : E) : g.hom (ModuleCat.freeMk x) = valueOne (b x) W := generator R b _ _
  refine relations f l hl (fun x => (he x).trans (generator R a _ x).symm) g ?_ ?_ z hz
  · intro x y
    rw [hb, hb, hb, hadd]
    rfl
  · intro r x
    rw [hb, hb, hsmul]
    rfl

include s in
private theorem unique_sections (h : ∀ W : X.Etale, IsAffine W.left → GeneratesAt s a W)
    {t t' : M ⟶ N} (e : ∀ x, a x ≫ t = a x ≫ t') : t = t' := by
  apply SectionExtension.unique _ (Scheme.AffineEtale.Spec X) a _ e
  intro V
  let W := (Scheme.AffineEtale.Spec X).obj V
  let R := etaleStructureRing O X
  let alg := (ground s W).hom.toAlgebra
  obtain ⟨l, hl, he⟩ := h W (by change IsAffine (Spec V.left.unop); infer_instance)
  let f : (ModuleCat.free (Γ(W.left, ⊤))).obj E ⟶ valueAt M W := (presentation R a).app (op W)
  exact generates f l hl (fun x => (he x).trans (generator R a _ x).symm)

variable (O) in
private def scalarFamily (I : Ideal k) (r : I) : line O X ⟶ line O X :=
  scale s (ULift.up r.val) (𝟙 _)

private theorem ground_flat [Flat s] (W : X.Etale) [IsAffine W.left] : (ground s W).hom.Flat := by
  have h : RingHom.Flat (Scheme.ΓSpecIso k).inv.hom := Flat.SpecMap_iff.1 (by infer_instance)
  have : Etale W.hom := W.prop
  have ha : IsAffine ((𝟭 Scheme).obj W.left) := inferInstanceAs (IsAffine W.left)
  exact RingHom.Flat.comp h (W.hom ≫ s).flat_appTop

variable (O) in
private theorem embed_ideal [Flat s] (I : Ideal k) (W : X.Etale) (hw : IsAffine W.left) :
    EmbedsAt s (scalarFamily O s I) W := by
  let alg := (ground s W).hom.toAlgebra
  have hf : Module.Flat k Γ(W.left, ⊤) := ground_flat s W
  refine ⟨idealAction Γ(W.left, ⊤) I, idealAction_injective (R := ↑Γ(W.left, ⊤)) I, ?_⟩
  intro x
  change (1 : Γ(W.left, ⊤)) • (ground s W).hom x.val = (ground s W).hom x.val * 1
  rw [one_smul, mul_one]

private theorem sections_injective [Flat s] (N : EtaleModules O X) [Injective N] :
    letI := linear O s
    Injective (ModuleCat.of (LargeScalar k) (line O X ⟶ N)) := by
  let lin := linear O s
  apply (Module.injective_iff_injective_object _ _).1
  apply Module.Baer.injective
  intro I g
  let u := (ULift.ringEquiv : LargeScalar k ≃+* k).symm.toRingHom
  let J := I.comap u
  let f (x : J) : I := ⟨u x.val, x.property⟩
  have ha (x y : J) : g (f (x + y)) = g (f x) + g (f y) := map_add g (f x) (f y)
  have hs (r : k) (x : J) : g (f (r • x)) = scale s (ULift.up r) (g (f x)) :=
    g.map_smul (u r) (f x)
  obtain ⟨t, ht⟩ := lift_sections s (scalarFamily O s J) (embed_ideal O s J) (g ∘ f) ha hs
  refine ⟨LinearMap.toSpanSingleton (LargeScalar k) _ t, ?_⟩
  intro x hx
  let y : J := ⟨x.down, hx⟩
  have e : (x • 𝟙 (line O X)) ≫ t = g ⟨x, hx⟩ := ht y
  rw [Linear.smul_comp, Category.id_comp] at e
  exact e

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Coefficients generate the direct image of the structure sheaf

For a cartesian coefficient square, the sections over any affine étale test of the source
are computed by a pushout of rings. In particular the family of coefficients is universal
for maps from the direct image of the structure sheaf into injectives.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SectionExtension
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open scoped AlgebraicGeometry TensorProduct

universe u

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    {X X' : Scheme.{u}} {g : X' ⟶ X} (H : EtaleRingedMapSource O g)
    {k : CommRingCat.{u}} (A : CommAlgCat.{u} k) (s : X ⟶ Spec k) (s' : X' ⟶ Spec (ordinaryRing A))
    (sq : IsPullback g s' s (Spec.map (CommRingCat.ofHom (algebraMap k A))))

private abbrev pushed := (pushScheme H).obj (line O X')

private def coefficient (x : A) : line O X ⟶ pushed H :=
  letI := H.continuous
  SheafOfModules.unitToPushforwardObjUnit H.ringMap ≫
    (pushScheme H).map (scale s' (ULift.up x) (𝟙 (line O X')))

variable (W : X.Etale)

private abbrev changedTest (g : X' ⟶ X) (W : X.Etale) := (etaleBaseChange g).obj W

private abbrev projectionRing (g : X' ⟶ X) (W : X.Etale) :
    Γ(W.left, ⊤) ⟶ Γ((changedTest g W).left, ⊤) := (pullback.fst W.hom g).appTop

private def readPushed : letI := (projectionRing g W).hom.toAlgebra
    valueAt (pushed H) W ≃ₗ[Γ(W.left, ⊤)] Γ((changedTest g W).left, ⊤) := by
  letI := (projectionRing g W).hom.toAlgebra
  letI := H.continuous
  refine { toFun := fun x => x, invFun := fun x => x, left_inv := fun x => rfl,
           right_inv := fun x => rfl, map_add' := fun x y => rfl, map_smul' := ?_ }
  intro r x
  change (show Γ((changedTest g W).left, ⊤) from (H.ringMap.hom.app (op W)).hom r) *
    (show Γ((changedTest g W).left, ⊤) from x) =
    (projectionRing g W).hom r * (show Γ((changedTest g W).left, ⊤) from x)
  rw [H.ringMap_eq]
  rfl

private theorem coefficient_value (x : A) : letI := (projectionRing g W).hom.toAlgebra
    readPushed H W (valueOne (coefficient H A s' x) W) = (ground s' (changedTest g W)).hom x := by
  let alg := (projectionRing g W).hom.toAlgebra
  let cont := H.continuous
  change (ground s' (changedTest g W)).hom x *
    (show Γ((changedTest g W).left, ⊤) from (H.ringMap.hom.app (op W)).hom 1) = _
  rw [map_one]
  exact mul_one _

include sq in
private theorem coefficient_pushout (hw : IsAffine W.left) :
    IsPushout (ground s W) (CommRingCat.ofHom (algebraMap k A)) (projectionRing g W)
      (ground s' (changedTest g W)) := by
  have ha : IsAffine ((𝟭 Scheme).obj W.left) := hw
  have p := (IsPullback.of_hasPullback W.hom g).paste_vert sq
  have h := isPushout_appTop_of_isPullback p
  refine h.of_iso (Scheme.ΓSpecIso k) (Iso.refl _) (Scheme.ΓSpecIso (ordinaryRing A))
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [ground]
  · exact Scheme.ΓSpecIso_naturality (show k ⟶ ordinaryRing A from
      CommRingCat.ofHom (algebraMap k A))
  · simp
  · simp [ground, changedTest, etaleBaseChange]

include sq in
private theorem coefficient_basis (hw : IsAffine W.left) :
    EmbedsAt s (coefficient H A s') W ∧ GeneratesAt s (coefficient H A s') W := by
  let R := Γ(W.left, ⊤)
  let S := Γ((changedTest g W).left, ⊤)
  let u := (ground s W).hom
  let v := (projectionRing g W).hom
  let w := (ground s' (changedTest g W)).hom
  let algR : Algebra k R := u.toAlgebra
  let algS : Algebra R S := v.toAlgebra
  let algA : Algebra A S := w.toAlgebra
  let algk : Algebra k S := (v.comp u).toAlgebra
  have hr : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq' rfl
  have h := coefficient_pushout A s s' sq W hw
  have ha : IsScalarTower k A S := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom h.w)
  obtain ⟨l, hl, he⟩ := pushout_generators (k := ↑k) (R := ↑R) (S := ↑S) (B := ↑A) h
  let e := readPushed H W
  let t := e.symm.toLinearMap.comp l
  have ht : Function.Bijective t := e.symm.bijective.comp hl
  have hv (x : A) : t ((1 : R) ⊗ₜ[k] x) = valueOne (coefficient H A s' x) W := by
    apply e.injective
    change e (e.symm (l _)) = _
    rw [LinearEquiv.apply_symm_apply, he]
    exact (coefficient_value H A s' W x).symm
  exact ⟨⟨t, ht.injective, hv⟩, ⟨t, ht.surjective, hv⟩⟩

include sq in
private theorem represents : letI := linear O s
    Copower.Represents (raised A) (fun x => coefficient H A s' x.down) := by
  let lin := linear O s
  constructor
  · intro I hI f
    let b (x : A) : line O X ⟶ I := f (ULift.up x)
    obtain ⟨t, ht⟩ := lift_sections s (coefficient H A s')
      (fun V hv => (coefficient_basis H A s s' sq V hv).1) b
      (fun x y => f.map_add (ULift.up x) (ULift.up y))
      (fun r x => f.map_smul (ULift.up r) (ULift.up x))
    exact ⟨t, fun x => ht x.down⟩
  · intro I hI f g e
    exact unique_sections s (coefficient H A s')
      (fun V hv => (coefficient_basis H A s s' sq V hv).2) (fun x => e (ULift.up x))

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Exactness and retracts of the coefficient-unit comparison

The unit comparison is natural in the complex over the original scheme, even before replacing
its inverse image by an injective complex. In particular its quasi-isomorphism locus is closed
under retracts and under extensions split on graded objects.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.CategoryTheory.Pretriangulated
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open MathlibExt.DGSource
open CochainComplex CochainComplex.HomComplex

universe u v
attribute [local instance] HasDerivedCategory.standard

section Split

variable {C : Type*} [Category* C] [Abelian C]

private theorem middle {S T : ShortComplex (CochainComplex C ℤ)} (σ : S.ShortExact)
    (τ : T.ShortExact)
    (f : S ⟶ T) (h : QuasiIso f.τ₁) (h' : QuasiIso f.τ₃) : QuasiIso f.τ₂ := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact isIso₂_of_isIso₁₃ (DerivedCategory.triangleOfSES.map σ τ f)
    (DerivedCategory.triangleOfSES_distinguished σ) (DerivedCategory.triangleOfSES_distinguished τ)
    (inferInstanceAs (IsIso (DerivedCategory.Q.map f.τ₁)))
    (inferInstanceAs (IsIso (DerivedCategory.Q.map f.τ₃)))

end Split

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    {X X' : Scheme.{u}} {g : X' ⟶ X} (H : EtaleRingedMapSource O g)
    {k : CommRingCat.{u}} (A : CommAlgCat.{u} k) (s : X ⟶ Spec k) (s' : X' ⟶ Spec (ordinaryRing A))
    (sq : g ≫ s = s' ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))

private abbrev roundTrip := etaleModulePullback H ⋙ pushScheme H
private abbrev roundComplex := (roundTrip H).mapHomologicalComplex (.up ℤ)

variable {V W Z U : CochainComplex (EtaleModules O X) ℤ} {K : Cochains (LargeScalar k)}
    (a : K ⟶ Scalar.concentrated (raised A))
    (L : letI := linear O s; Copower K V Z) (M : letI := linear O s; Copower K W U)

private def unitFamily (V : CochainComplex (EtaleModules O X) ℤ) :=
  canonical H A s s' sq V ((inverseComplex H).obj V) (𝟙 _)

private theorem unitFamily_natural (f : V ⟶ W) :
    after H A s (unitFamily H A s s' sq V) ((inverseComplex H).map f) =
      before H A s (unitFamily H A s s' sq W) f := by
  have h := normalized_after H A s s' _ _ (canonical_normalized H A s s' sq V _ (𝟙 _))
    ((inverseComplex H).map f)
  have h' := normalized_before H A s s' _ _ (canonical_normalized H A s s' sq W _ (𝟙 _)) f
  rw [Category.id_comp] at h
  rw [Category.comp_id] at h'
  exact normalized_unique H A s s' _ _ h h'

private def unitMap : Z ⟶ (roundComplex H).obj V :=
  letI := linear O s
  L.descMap (a ≫ unitFamily H A s s' sq V)

private theorem unitMap_natural (f : V ⟶ W) : letI := linear O s
    unitMap H A s s' sq a L ≫ (roundComplex H).map f =
      L.transport M f ≫ unitMap H A s s' sq a M := by
  let lin := linear O s
  have e := unitFamily_natural H A s s' sq f
  unfold after before at e
  rw [unitMap, unitMap, post_desc, Copower.transport_desc, Category.assoc, Category.assoc]
  exact congrArg (fun b => L.descMap (a ≫ b)) e

private theorem unit_extension (S : ShortComplex (CochainComplex (EtaleModules O X) ℤ))
    (σ : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting)
    (h₁ : UnitComputes H A s s' sq S.X₁) (h₃ : UnitComputes H A s s' sq S.X₃) :
    UnitComputes H A s s' sq S.X₂ := by
  let lin := linear O s
  intro K a U M ha hle hp hs
  have : Small.{u} (LargeScalar k) := small_ulift _
  obtain ⟨Z, ⟨L⟩⟩ := Copower.exists_of_small K hs S.X₁
  obtain ⟨V, ⟨N⟩⟩ := Copower.exists_of_small K hs S.X₃
  let e : Copower.short S L M N ⟶ S.map (roundComplex H) :=
    ShortComplex.homMk (unitMap H A s s' sq a L) (unitMap H A s s' sq a M)
      (unitMap H A s s' sq a N) (unitMap_natural H A s s' sq a L M S.f)
      (unitMap_natural H A s s' sq a M N S.g)
  exact middle (Copower.shortExact S σ L M N)
    (CochainComplex.mappingCone.degreewiseSplit_map_shortExact (roundTrip H) S σ) e
    (h₁ K a Z L ha hle hp hs) (h₃ K a V N ha hle hp hs)

private theorem unit_retract (r : Retract V W) (h : UnitComputes H A s s' sq W) :
    UnitComputes H A s s' sq V := by
  let lin := linear O s
  intro K a Z L ha hle hp hs
  have : Small.{u} (LargeScalar k) := small_ulift _
  obtain ⟨U, ⟨M⟩⟩ := Copower.exists_of_small K hs W
  let t := unitMap H A s s' sq a L
  let t' := unitMap H A s s' sq a M
  have ht' : QuasiIso t' := h K a U M ha hle hp hs
  have e : L.transport M r.i ≫ M.transport L r.r = 𝟙 _ := by
    rw [Copower.transport_comp, r.retract]
    apply Cochain.ofHom_injective
    rw [← Copower.graded_ofHom, Copower.graded_id]
  have hi : t ≫ (roundComplex H).map r.i = L.transport M r.i ≫ t' :=
    unitMap_natural H A s s' sq a L M r.i
  have hr : t' ≫ (roundComplex H).map r.r = M.transport L r.r ≫ t :=
    unitMap_natural H A s s' sq a M L r.r
  let Q := DerivedCategory.Q (C := EtaleModules O X)
  change QuasiIso t
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine ⟨Q.map ((roundComplex H).map r.i) ≫ inv (Q.map t') ≫ Q.map (M.transport L r.r), ?_, ?_⟩
  · change Q.map t ≫ _ = _
    rw [← Category.assoc, ← Q.map_comp, hi, Q.map_comp, Category.assoc,
      IsIso.hom_inv_id_assoc, ← Q.map_comp, e, Q.map_id]
  · change _ ≫ Q.map t = _
    rw [Category.assoc, Category.assoc, ← Q.map_comp, ← hr, Q.map_comp,
      IsIso.inv_hom_id_assoc, ← Q.map_comp, ← Functor.map_comp, r.retract,
      CategoryTheory.Functor.map_id, Q.map_id]

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## The coefficient unit comparison from the structure sheaf

For a bounded strict perfect presentation, it is enough to check the unit comparison on the
structure sheaf placed in one arbitrary degree. The result follows by the finite filtration,
using the termwise retracts onto finite sums of copies of the structure sheaf.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.BoundedFiltration
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open CochainComplex CochainComplex.HomComplex HomologicalComplex

universe u
attribute [local instance] HasDerivedCategory.standard

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    {X X' : Scheme.{u}} {g : X' ⟶ X} (H : EtaleRingedMapSource O g)
    {k : CommRingCat.{u}} (A : CommAlgCat.{u} k) (s : X ⟶ Spec k) (s' : X' ⟶ Spec (ordinaryRing A))
    (sq : g ≫ s = s' ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))

private theorem unit_zero (V : CochainComplex (EtaleModules O X) ℤ) (hv : IsZero V) :
    UnitComputes H A s s' sq V := by
  let lin := linear O s
  intro K a Z M ha hle hp hs
  have hz : IsZero Z := by
    rw [IsZero.iff_id_eq_zero]
    apply Cochain.ofHom_injective
    rw [← M.graded_id, (IsZero.iff_id_eq_zero _).1 hv, M.graded_ofHom, M.transport_zero]
  have hy := (roundComplex H).map_isZero hv
  change QuasiIso (unitMap H A s s' sq a M)
  have : IsIso (unitMap H A s s' sq a M) := ⟨0, hz.eq_of_src _ _, hy.eq_of_src _ _⟩
  infer_instance

private theorem unit_closed : BoundedFiltration.Closed
    (C := EtaleModules O X) (fun V => UnitComputes H A s s' sq V) where
  zero := unit_zero H A s s' sq
  retract := unit_retract H A s s' sq
  extension := unit_extension H A s s' sq

/- The structure sheaf in degree `i`, as a complex of étale modules. -/
abbrev structureIn (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (X : Scheme.{u}) (i : ℤ) :=
  (single (EtaleModules O X) (.up ℤ) i).obj (SheafOfModules.unit (etaleStructureRing O X))

/- `UnitComputes` holds for the structure sheaf in every degree. -/
def LineComparison : Prop := ∀ i : ℤ, UnitComputes H A s s' sq (structureIn O X i)

section Spectrum

variable {S : CommRingCat.{u}} {f : X' ⟶ Spec S} (G : EtaleRingedMapSource O f)
    (J : AffineEtaleModuleSource O S) (b : Spec S ⟶ Spec k)
    (e : f ≫ b = s' ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))

private theorem term_comparison (hl : LineComparison G A b s' e)
    (M : ModuleCat.{u} S) [Module.Finite S M] [Module.Projective S M] (i : ℤ) :
    UnitComputes G A b s' e ((single _ (.up ℤ) i).obj (J.functor.obj M)) := by
  let R := etaleStructureRing O (Spec S)
  let V := MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells.cell R (identityTest S)
  let F := single (EtaleModules O (Spec S)) (.up ℤ) i
  have h : UnitComputes G A b s' e (F.obj V) :=
    unit_retract G A b s' e ((Retract.ofIso (unitCell R).symm).map F) (hl i)
  obtain ⟨n, ⟨r⟩⟩ := term_retract J M
  exact unit_retract G A b s' e (r.map F)
    (single_sum (unit_closed G A b s' e) (fun _ : Fin n => V) i (fun _ => h))

private theorem strict_from_line (hl : LineComparison G A b s' e) (P : StrictPerfectComplex S) :
    UnitComputes G A b s' e (associatedEtaleComplex J P.complex) := by
  let V := associatedEtaleComplex J P.complex
  have hv : V.IsStrictlyGE P.lower := (isStrictlyGE_iff _ _).2 fun i hi =>
    J.functor.map_isZero (P.outside i (.inl hi))
  have hv' : V.IsStrictlyLE P.upper := (isStrictlyLE_iff _ _).2 fun i hi =>
    J.functor.map_isZero (P.outside i (.inr hi))
  refine bounded (unit_closed G A b s' e) V P.lower P.upper ?_
  intro i _ _
  have := P.finite i
  have := P.projective i
  exact term_comparison A s' G J b e hl (P.complex.X i) i

/- The condition `LineComparison` for flat `b` implies `StrictUnit`. -/
theorem strictUnit_of_line (V : CochainComplex (EtaleModules O (Spec S)) ℤ)
    (h : ∀ (p : IsPullback f s' b (Spec.map (CommRingCat.ofHom (algebraMap k A)))),
      Flat b → LineComparison G A b s' p.w) : StrictUnit G J A b s' V :=
  fun p hb P _ => strict_from_line A s' G J b p.w (h p hb) P

end Spectrum

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## The affine coefficient unit on a single copy of the structure sheaf

The adjunction transports the identity on the pulled-back structure sheaf to the actual ring
map. Under this identification the coefficient legs are precisely the generators calculated
on affine tests. Flatness therefore gives the comparison for a resolution of the coefficients.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open CochainComplex CochainComplex.HomComplex HomologicalComplex

universe u

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    {X X' : Scheme.{u}} {g : X' ⟶ X} (H : EtaleRingedMapSource O g)
    {k : CommRingCat.{u}} (A : CommAlgCat.{u} k) (s : X ⟶ Spec k) (s' : X' ⟶ Spec (ordinaryRing A))
    (sq : IsPullback g s' s (Spec.map (CommRingCat.ofHom (algebraMap k A))))

private def etale_top (W : X.Etale) [IsIso W.hom] : IsTerminal W := by
  refine IsTerminal.ofUniqueHom
    (fun V => MorphismProperty.Over.homMk (V.hom ≫ inv W.hom) (by simp)) ?_
  intro V f
  apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
  change f.left = V.hom ≫ inv W.hom
  rw [← MorphismProperty.Over.w f, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/- Base change of étale schemes along `g` is a final functor. -/
theorem etale_final (g : X' ⟶ X) : (etaleBaseChange g).Final := by
  let W := Scheme.Etale.mk (𝟙 X)
  have hw : IsIso W.hom := inferInstanceAs (IsIso (𝟙 X))
  have hw' : IsIso ((etaleBaseChange g).obj W).hom :=
    (IsPullback.of_hasPullback W.hom g).isIso_snd_of_isIso
  exact final_of_top (etaleBaseChange g) W (etale_top W) (etale_top _)

/- The pullback of the structure module is the structure module. -/
def pullLine : (etaleModulePullback H).obj (line O X) ≅ line O X' := by
  letI := H.continuous
  letI := H.rightAdjoint
  letI := etale_final g
  exact unitIsoOfFinal H.ringMap

private theorem pullLine_unit : letI := H.continuous
    (etaleAdj H).homEquiv _ _ (pullLine H).hom =
      SheafOfModules.unitToPushforwardObjUnit H.ringMap := by
  let cont := H.continuous
  exact ((etaleAdj H).homEquiv (line O X) (line O X')).apply_symm_apply
    (SheafOfModules.unitToPushforwardObjUnit H.ringMap)

private def identifyLine (i : ℤ) : ((roundComplex H).obj (structureIn O X i)).X i ≅ pushed H :=
  (pushScheme H).mapIso ((etaleModulePullback H).mapIso (singleObjXSelf (.up ℤ) i (line O X)) ≪≫
    pullLine H)

private theorem adjoint_scale {C D : Type*} [Category* C] [Category* D]
    [Preadditive D] {R : Type*} [CommRing R] [Linear R D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {M N : C} (e : M ≅ N)
    {L : D} (t : F.obj N ⟶ L) (c : R) :
    e.inv ≫ adj.homEquiv M (F.obj M) (c • 𝟙 _) ≫ G.map (F.map e.hom ≫ t) =
      adj.homEquiv N L t ≫ G.map (c • 𝟙 L) := by
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id,
    Category.id_comp, Linear.comp_smul, Category.comp_id]

private theorem scaled_unit {M : EtaleModules O X} (e : M ≅ line O X) (x : A) :
    e.inv ≫ (etaleAdj H).homEquiv M ((etaleModulePullback H).obj M)
      (scale s' (ULift.up x) (𝟙 ((etaleModulePullback H).obj M))) ≫
        (pushScheme H).map ((etaleModulePullback H).map e.hom ≫ (pullLine H).hom) =
    coefficient H A s' x := by
  let cont := H.continuous
  let lin := linear O s'
  have h := adjoint_scale (etaleAdj H) e (pullLine H).hom (ULift.up x : LargeScalar
    (ordinaryRing A))
  rw [pullLine_unit] at h
  exact h

include sq in
private theorem read_coefficient (i : ℤ) (x : raised A) : letI := linear O s
    Copower.atDegree (unitFamily H A s s' sq.w (structureIn O X i)) (identifyLine H i) x =
      coefficient H A s' x.down := by
  let lin := linear O s
  let lin' := linear O s'
  let V := structureIn O X i
  let Y := (inverseComplex H).obj V
  change (singleObjXSelf (.up ℤ) i (line O X)).inv ≫
    (readScalar (canonical H A s s' sq.w V Y (𝟙 _)) x).v i i (add_zero _) ≫ _ = _
  rw [canonical_normalized H A s s' sq.w V Y (𝟙 _) x, Cochain.id_comp,
    equiv_v, scaleCochain, Cochain.smul_v, Cochain.ofHom_v, HomologicalComplex.id_f]
  exact scaled_unit H A s' (singleObjXSelf (.up ℤ) i (line O X)) x.down

include sq in
/- For a flat structure map, `LineComparison` holds. -/
theorem line_comparison [Flat s] : LineComparison H A s s' sq.w := by
  let lin := linear O s
  have h := ModulePoint.injectives_detect (etaleStructureRing O X)
    (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X)
  have : Small.{u} (LargeScalar k) := small_ulift _
  have : Small.{u} (raised A) := small_ulift _
  intro i K r Z L hr _ _ _
  exact Copower.single_comparison (unitFamily H A s s' sq.w (structureIn O X i))
    (identifyLine H i) (fun x => coefficient H A s' x.down) h (sections_injective s)
    (represents H A s s' sq) (read_coefficient H A s s' sq i)
    (fun j hj => (roundTrip H).map_isZero (isZero_single_obj_X (.up ℤ) i (line O X) j hj)) r L

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end

/-!
## Direct image of a strict affine perfect presentation

An exact covering resolution of affine étale cells, exact in positive degrees also on maps
into the structure sheaf, suffices for the comparison of the ordinary direct images. Only the
specified resolution of the inverse image of the strict complex needs to be K-injective.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.BoundedFiltration
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringVanishing
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison
open HomologicalComplex

universe u
attribute [local instance] HasDerivedCategory.standard HasExt.standard

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} {X : Scheme.{u}}
    {S : CommRingCat.{u}} {g : X ⟶ Spec S} (H : EtaleRingedMapSource O g)
    (J : AffineEtaleModuleSource O S)

/- The free cell on an étale scheme `W`. -/
abbrev affineCell (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (W : X.Etale) :=
  cell (etaleStructureRing O X) W

/- The free cells on étale schemes with affine source. -/
def OnAffine (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (X : Scheme.{u}) :
    ObjectProperty (EtaleModules O X) := fun M =>
  ∃ W : X.Etale, IsAffine W.left ∧ Nonempty (M ≅ affineCell O W)

/- The structure sheaf satisfies `Refines` for affine cells. -/
def AffineResolutions (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (X : Scheme.{u}) : Prop :=
  Refines (OnAffine O X) (line O X)

/- The free cell on the affine étale test `i`. -/
abbrev testCell (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (X : Scheme.{u})
    (i : SmallModel.{u} X.AffineEtale) := affineCell O (smallTest X i)

private theorem detects_cells (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (X : Scheme.{u}) :
    FixedComparison.Detects (testCell O X) := by
  intro M N a b h
  let R := etaleStructureRing O X
  apply smallTest_detects R
  intro i x
  let E := sections R (smallTest X i) M
  have he := congrArg (sections R (smallTest X i) N) (h i (E.symm x))
  rw [sections_post, sections_post] at he
  change (a.val.app _).hom (E (E.symm x)) = (b.val.app _).hom (E (E.symm x)) at he
  rwa [Equiv.apply_symm_apply] at he

private theorem image_cell [IsAffine X] (i : SmallModel.{u} (Spec S).AffineEtale) :
    OnAffine O X ((etaleModulePullback H).obj (testCell O (Spec S) i)) := by
  let W := smallTest (Spec S) i
  let cont := H.continuous
  have ha : IsAffine W.left := by
    let V := (equivSmallModel.{u} (Spec S).AffineEtale).inverse.obj i
    change IsAffine (Spec V.left.unop)
    infer_instance
  have ha' : IsAffine ((𝟭 Scheme).obj W.left) := ha
  have hg : IsAffineHom g := isAffineHom_of_isAffine g
  exact ⟨changedTest g W, IsAffine.of_isPullback (IsPullback.of_hasPullback W.hom g),
    ⟨mapCell H.ringMap (etaleAdj H) W⟩⟩

/- The pullback of a finite free module on the identity test is a sum of copies of the unit. -/
def pullFreeLine (n : ℕ) :
    (etaleModulePullback H).obj (freeLine (etaleStructureRing O (Spec S)) n) ≅
      ∐ fun _ : Fin n => line O X := by
  let F := etaleModulePullback H
  letI hF : F.IsLeftAdjoint := (etaleAdj H).isLeftAdjoint
  letI : HasColimitsOfShape (Discrete (Fin n)) (EtaleModules O X) :=
    @HasFiniteColimits.out _ _ (by infer_instance) _ _ _
  let V := fun _ : Fin n => affineCell O (identityTest S)
  let e := F.mapIso (unitCell (etaleStructureRing O (Spec S))).symm ≪≫ pullLine H
  exact PreservesCoproduct.iso F V ≪≫ Sigma.mapIso (fun _ : Fin n => e)

private theorem pulled_computes (h : AffineResolutions O X) (M : EtaleModules O X)
    (hm : OnAffine O X M)
    (P : StrictPerfectComplex S) :
    FixedComparison.Computes (test M) ((inverseComplex H).obj
      (associatedEtaleComplex J P.complex)) := by
  let V : CochainComplex (EtaleModules O X) ℤ :=
    (inverseComplex H).obj (associatedEtaleComplex J P.complex)
  let F := J.functor ⋙ etaleModulePullback H
  have h₁ : V.IsStrictlyGE P.lower := (CochainComplex.isStrictlyGE_iff V _).2 fun i hi =>
    F.map_isZero (P.outside i (.inl hi))
  have h₂ : V.IsStrictlyLE P.upper := (CochainComplex.isStrictlyLE_iff V _).2 fun i hi =>
    F.map_isZero (P.outside i (.inr hi))
  let c := closed (test M)
  refine bounded c V P.lower P.upper ?_
  intro i _ _
  have hv : FixedComparison.Computes (test M) (structureIn O X i) :=
    single_computes M (line O X) (fun n hn x => vanishing h n hn hm x) i
  have := P.finite i
  have := P.projective i
  obtain ⟨n, ⟨r⟩⟩ := term_retract J (P.complex.X i)
  let e := (r.map (etaleModulePullback H)).trans (Retract.ofIso (pullFreeLine H n))
  exact c.retract (e.map (single _ (.up ℤ) i))
    (single_sum c (fun _ : Fin n => line O X) i (fun _ => hv))

/- The condition `AffineResolutions` implies `StrictPush`. -/
theorem push_of_resolutions (V : CochainComplex (EtaleModules O (Spec S)) ℤ)
    (Y : CochainComplex (EtaleModules O X) ℤ)
    (h : IsAffine X → AffineResolutions O X) : StrictPush H J V Y := by
  intro hX hY P _ t ht
  exact map_quasiIso _ (etaleAdj H) (detects_cells O (Spec S)) t
    (fun i => pulled_computes H J (h hX) _ (image_cell H i) P)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

end
