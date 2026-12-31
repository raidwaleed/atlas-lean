/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.ChartScheme
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.SaturatedPushout
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.SmallCharts

/-!
# The local model of a fine saturated pullback

Let `f : X ⟶ Z` and `h : T ⟶ Z` be log morphisms with charts `P →* Q` and `P →* R`, where the
first one is Kummer and `R` is fine and saturated, and let `S` be the saturated pushout of `Q`
and `R` over `P`. The pullback of the chart comparison of `f` to `T ×[ℤ[R]] ℤ[S]`, with the log
structure given by `S`, represents the pullback of `f` and `h` on fine saturated log schemes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry EtaleLogNativeCategory
open KatoChartCoefficientModels GeometricLogGhosts NativeKummerFlatModels

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

/- The elements of a monoid as regular functions on the spectrum of its monoid algebra. -/
def monomialHom (S : CommMonCat.{0}) : S →* Γ(monoidScheme S, ⊤) where
  toFun := monomial
  map_one' := (congrArg (Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ S))).inv
    (map_one (MonoidAlgebra.of ℤ S))).trans (map_one (Scheme.ΓSpecIso _).inv.hom)
  map_mul' s t := (congrArg (Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ S))).inv
    (map_mul (MonoidAlgebra.of ℤ S) s t)).trans (map_mul (Scheme.ΓSpecIso _).inv.hom _ _)

private theorem monoidSchemeMap_comp {P Q R : CommMonCat.{0}} (a : P →* Q) (b : Q →* R) :
    monoidSchemeMap b ≫ monoidSchemeMap a = monoidSchemeMap (b.comp a) := by
  apply monoidScheme_hom_ext
  intro p
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, monoidSchemeMap_appTop,
    monoidSchemeMap_appTop, monoidSchemeMap_appTop]
  rfl

variable (D : RegularSectionComparisons)
  {X Z T : LogScheme.{0}} {f : EtaleLogSchemes.Hom X Z} {h : EtaleLogSchemes.Hom T Z}
  {CX : SmallChart X} {CZ : SmallChart Z} {CT : SmallChart T}
  (A : ChartMorphism D f CX CZ) (B : ChartMorphism D h CT CZ)

/- The saturated pushout of the monoids of the charts. -/
abbrev localMonoid : CommMonCat.{0} := .of (saturatedPushout A.monoidMap B.monoidMap)

/- The homomorphism from the monoid of the chart of `X`. -/
abbrev localInl : CX.monoid →* localMonoid D A B := saturatedPushoutInl _ _

/- The homomorphism from the monoid of the chart of `T`. -/
abbrev localInr : CT.monoid →* localMonoid D A B := saturatedPushoutInr _ _

private theorem monoidSchemeMap_localInl :
    monoidSchemeMap (localInl D A B) ≫ monoidSchemeMap A.monoidMap =
      monoidSchemeMap (localInr D A B) ≫ monoidSchemeMap B.monoidMap := by
  rw [monoidSchemeMap_comp, monoidSchemeMap_comp]
  congr 1
  ext p
  exact congrArg Subtype.val (saturatedPushout_condition A.monoidMap B.monoidMap p)

/- The base change of the target `T` to the monoid of the local model. -/
abbrev targetScheme : Scheme.{0} :=
  pullback (schemeMap D CT) (monoidSchemeMap (localInr D A B))

/- The map from the base change of `T` to the base change of `Z`. -/
def toComparisonTarget : targetScheme D A B ⟶
    pullback (schemeMap D CZ) (monoidSchemeMap A.monoidMap) :=
  pullback.lift (pullback.fst _ _ ≫ h.map) (pullback.snd _ _ ≫ monoidSchemeMap (localInl D A B)) (by
    rw [Category.assoc, B.square, ← Category.assoc, pullback.condition, Category.assoc,
      Category.assoc, monoidSchemeMap_localInl])

theorem toComparisonTarget_fst : toComparisonTarget D A B ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ h.map :=
  pullback.lift_fst _ _ _

theorem toComparisonTarget_snd : toComparisonTarget D A B ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ monoidSchemeMap (localInl D A B) :=
  pullback.lift_snd _ _ _

/- The underlying scheme of the local model. -/
abbrev localScheme : Scheme.{0} :=
  pullback (chartComparison D A) (toComparisonTarget D A B)

/- The projection of the local model to the spectrum of its monoid algebra. -/
def localToMonoidScheme : localScheme D A B ⟶ monoidScheme (localMonoid D A B) :=
  pullback.snd _ _ ≫ pullback.snd _ _

/- The projection of the local model to `T`. -/
def localToTarget : localScheme D A B ⟶ T.scheme :=
  pullback.snd _ _ ≫ pullback.fst _ _

private theorem localScheme_fst_chart :
    pullback.fst (chartComparison D A) (toComparisonTarget D A B) ≫ schemeMap D CX =
      localToMonoidScheme D A B ≫ monoidSchemeMap (localInl D A B) := by
  have h₁ : chartComparison D A ≫ pullback.snd _ _ = schemeMap D CX := pullback.lift_snd _ _ _
  rw [← h₁, ← Category.assoc, pullback.condition, Category.assoc, toComparisonTarget_snd,
    localToMonoidScheme, Category.assoc]

theorem localScheme_fst_map : pullback.fst (chartComparison D A) (toComparisonTarget D A B) ≫
    f.map = localToTarget D A B ≫ h.map := by
  have h₁ : chartComparison D A ≫ pullback.fst _ _ = f.map := pullback.lift_fst _ _ _
  rw [← h₁, ← Category.assoc, pullback.condition, Category.assoc, toComparisonTarget_fst,
    localToTarget, Category.assoc]

private theorem localToTarget_chart : localToTarget D A B ≫ schemeMap D CT =
    localToMonoidScheme D A B ≫ monoidSchemeMap (localInr D A B) := by
  rw [localToTarget, Category.assoc, pullback.condition, localToMonoidScheme, Category.assoc]

/- The regular functions on the local model given by the elements of its monoid. -/
def localFunctions : liftedMonoid (localMonoid D A B) →* Γ(localScheme D A B, ⊤) :=
  (((localToMonoidScheme D A B).appTop.hom : _ →* _).comp (monomialHom _)).comp
    (MulEquiv.ulift : ULift.{1} (localMonoid D A B) ≃* localMonoid D A B).toMonoidHom

/- The local model as a log scheme. -/
abbrev localLog : LogScheme.{0} := chartLogScheme D (localScheme D A B) (localFunctions D A B)

/- The global sections of the local model given by the elements of its monoid. -/
def localSections : localMonoid D A B →* GlobalSections (localLog D A B) :=
  (chartLogSection D (localScheme D A B) (localFunctions D A B)).hom.comp
    (MulEquiv.ulift.symm : localMonoid D A B ≃* ULift.{1} (localMonoid D A B)).toMonoidHom

theorem isChartOver_localSections : IsChartOver (liftHom (localSections D A B)) :=
  isChartOver_chartLogSection D (localScheme D A B) (localFunctions D A B)

theorem globalValue_localSections (s : localMonoid D A B) :
    globalValue D (localLog D A B) (localSections D A B s) =
      (localToMonoidScheme D A B).appTop (monomial s) :=
  globalValue_chartLogSection D (localScheme D A B) (localFunctions D A B) (ULift.up s)

section Maps

variable [InverseImageTheory.{0}]

omit [InverseImageTheory.{0}] in
private theorem localToSource_compatible (p : liftedMonoid CX.monoid) :
    globalValue D (localLog D A B) (liftHom ((localSections D A B).comp (localInl D A B)) p) =
      (pullback.fst (chartComparison D A) (toComparisonTarget D A B)).appTop
        (globalValue D X (logGenerator CX p)) := by
  refine (globalValue_localSections D A B (localInl D A B p.down)).trans ?_
  have e := congrArg (fun q ↦ q.appTop (monomial p.down)) (localScheme_fst_chart D A B)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, monoidSchemeMap_appTop, schemeMap_appTop] at e
  exact e.symm

omit [InverseImageTheory.{0}] in
private theorem localToTarget_compatible (p : liftedMonoid CT.monoid) :
    globalValue D (localLog D A B) (liftHom ((localSections D A B).comp (localInr D A B)) p) =
      (localToTarget D A B).appTop (globalValue D T (logGenerator CT p)) := by
  refine (globalValue_localSections D A B (localInr D A B p.down)).trans ?_
  have e := congrArg (fun q ↦ q.appTop (monomial p.down)) (localToTarget_chart D A B)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, monoidSchemeMap_appTop, schemeMap_appTop] at e
  exact e.symm

/- The log morphism from the local model to `X`. -/
def localToSourceHom : EtaleLogSchemes.Hom (localLog D A B) X :=
  homOfChart D (isChartOver_logGenerator CX) (s := pullback.fst _ _)
    (ψ := liftHom ((localSections D A B).comp (localInl D A B)))
      (by exact localToSource_compatible D A B)

/- The log morphism from the local model to `T`. -/
def localToTargetHom : EtaleLogSchemes.Hom (localLog D A B) T :=
  homOfChart D (isChartOver_logGenerator CT) (s := localToTarget D A B)
    (ψ := liftHom ((localSections D A B).comp (localInr D A B)))
      (by exact localToTarget_compatible D A B)

theorem globalPull_localToSourceHom (q : CX.monoid) :
    globalPull (localToSourceHom D A B) (chartHom CX q) = localSections D A B (localInl D A B q) :=
  globalPull_homOfChart D (isChartOver_logGenerator CX) (localToSource_compatible D A B)
    (ULift.up q)

theorem globalPull_localToTargetHom (r : CT.monoid) :
    globalPull (localToTargetHom D A B) (chartHom CT r) = localSections D A B (localInr D A B r) :=
  globalPull_homOfChart D (isChartOver_logGenerator CT) (localToTarget_compatible D A B)
    (ULift.up r)

variable (hS : IsFineMonoid (liftedMonoid (localMonoid D A B)))

/- The chart of the local model. -/
def localChart : SmallChart (localLog D A B) :=
  smallChartOf (localMonoid D A B) hS (localSections D A B) (isChartOver_localSections D A B)

omit [InverseImageTheory.{0}] in
theorem chartHom_localChart (s : localMonoid D A B) :
    chartHom (localChart D A B hS) s = localSections D A B s :=
  chartHom_smallChartOf _ hS _ (isChartOver_localSections D A B) s

/- The chart of the projection of the local model to `T`. -/
def localChartMorphism :
    ChartMorphism D (localToTargetHom D A B) (localChart D A B hS) CT :=
  chartMorphismOfGlobalPull D (localInr D A B) fun r ↦
    (globalPull_localToTargetHom D A B r).trans (chartHom_localChart D A B hS _).symm

/- The chart comparison of the projection to `T` is a base change of that of `f`. -/
theorem chartComparison_localChartMorphism :
    chartComparison D (localChartMorphism D A B hS) =
      pullback.snd (chartComparison D A) (toComparisonTarget D A B) := by
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · refine (pullback.lift_snd _ _ _).trans ?_
    apply monoidScheme_hom_ext
    intro s
    refine (schemeMap_appTop D (localChart D A B hS) s).trans ?_
    rw [chartHom_localChart]
    exact globalValue_localSections D A B s

end Maps

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
