/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.LocalModelUniversal
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.StrictPullback
import MathlibExt.AlgebraicGeometry.FinitePresentationOfComp

/-!
# Charts of a local fine saturated pullback

Let `f : X ⟶ Z` be a morphism of fine saturated log schemes whose underlying morphism is locally of
finite presentation, with a Kummer chart whose chart comparison is flat, and let `h : T ⟶ Z` be a
morphism with a chart whose monoid at `T` is saturated. The pullback of `f` along `h` exists in the
category of fine saturated log schemes. Its projection to `T` has a Kummer chart whose chart
comparison is flat, and its underlying morphism is locally of finite presentation.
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

/- A log scheme with a global fine saturated chart is fine and saturated. -/
theorem isFineSaturated_of_isChartOver {X : LogScheme.{0}} {P : CommMonCat.{1}}
    {φ : P ⟶ GlobalSections X} (hφ : IsChartOver φ) (hP : IsFineSaturatedMonoid P) :
    X.IsFineSaturated :=
  (hasCharts_iff _).mpr fun _ _ _ x ↦
    ⟨identityEtale X.scheme, Over.homMk x (Category.comp_id _), P, φ, hP, hφ⟩

/- Homomorphisms of finitely generated monoids give finitely presented morphisms of the spectra
of the monoid algebras. -/
theorem locallyOfFinitePresentation_monoidSchemeMap {P Q : CommMonCat.{0}} (a : P →* Q)
    [IsMulFG P] [IsMulFG Q] : LocallyOfFinitePresentation (monoidSchemeMap a) := by
  have hP : IsNoetherianRing (MonoidAlgebra ℤ P) := by
    have : Algebra.FiniteType ℤ (MonoidAlgebra ℤ P) := MonoidAlgebra.finiteType_of_fg
    exact Algebra.FiniteType.isNoetherianRing ℤ _
  have hQ : (algebraMap ℤ (MonoidAlgebra ℤ Q)).FiniteType :=
    (MonoidAlgebra.finiteType_of_fg : Algebra.FiniteType ℤ (MonoidAlgebra ℤ Q)) |> fun h ↦ by
      rwa [RingHom.finiteType_algebraMap]
  have ha : (monoidRingMap a).FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (MonoidAlgebra ℤ P)) ?_
    convert hQ
    exact RingHom.ext_int _ _
  exact (LocallyOfFinitePresentation.SpecMap_iff _).mpr
    (RingHom.FinitePresentation.of_finiteType.mp ha)

variable [InverseImageTheory.{0}] [N : NativeCategoryModel.{0}] (D : RegularSectionComparisons)
  {X Z T : FineSaturatedSchemes}

/- The local model of the pullback with its chart. -/
theorem exists_local_pullback (f : X ⟶ Z) (h : T ⟶ Z) {CX : SmallChart X.obj}
    {CZ : SmallChart Z.obj} {CT : SmallChart T.obj} (A : ChartMorphism D f.hom CX CZ)
    (B : ChartMorphism D h.hom CT CZ) (hK : IsKummerMonoidMap (CommMonCat.ofHom A.monoidMap))
    (hflat : Flat (chartComparison D A)) (hR : HasRoots CT.monoid)
    (hf : LocallyOfFinitePresentation f.hom.map) :
    ∃ (V : FineSaturatedSchemes) (p : V ⟶ X) (q : V ⟶ T) (CV : SmallChart V.obj)
      (M : ChartMorphism D q.hom CV CT), IsPullback p q f h ∧
        IsKummerMonoidMap (CommMonCat.ofHom M.monoidMap) ∧ Flat (chartComparison D M) ∧
          LocallyOfFinitePresentation q.hom.map := by
  obtain ⟨_, _⟩ := (isFineMonoid_liftedMonoid_iff _).mp CX.fine
  obtain ⟨_, _⟩ := (isFineMonoid_liftedMonoid_iff _).mp CZ.fine
  obtain ⟨_, _⟩ := (isFineMonoid_liftedMonoid_iff _).mp CT.fine
  have hS : IsFineMonoid (liftedMonoid (localMonoid D A B)) :=
    (isFineMonoid_liftedMonoid_iff _).mpr ⟨inferInstance, isMulFG_saturatedPushout _ _ hK hR⟩
  have hS' : IsFineSaturatedMonoid (liftedMonoid (localMonoid D A B)) := by
    have := isIntegralMonoid_iff.mp hS.1
    exact ⟨hS, isSaturatedMonoid_of_hasRoots (hasRoots_liftedMonoid
      (hasRoots_saturatedPushout A.monoidMap B.monoidMap))⟩
  let V : FineSaturatedSchemes := ⟨localLog D A B,
    isFineSaturated_of_isChartOver (isChartOver_localSections D A B) hS'⟩
  let p : V ⟶ X := ObjectProperty.homMk (localFst D A B)
  let q : V ⟶ T := ObjectProperty.homMk (localSnd D A B)
  have hw : p ≫ f = q ≫ h := ObjectProperty.hom_ext _ (local_condition D A B)
  refine ⟨V, p, q, localChart D A B hS, localChartMorphism D A B hS, ?_, ?_, ?_, ?_⟩
  · have key (s : PullbackCone f h) : ∃ c : s.pt ⟶ V, c ≫ p = s.fst ∧ c ≫ q = s.snd := by
      obtain ⟨c, h₁, h₂⟩ := exists_local_lift D A B s.pt.property s.fst.hom s.snd.hom
        (congrArg InducedCategory.Hom.hom s.condition)
      exact ⟨ObjectProperty.homMk c, ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩
    choose l hl₁ hl₂ using key
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw l hl₁ hl₂ fun s m h₁ h₂ ↦ ?_⟩⟩
    exact ObjectProperty.hom_ext _ (local_hom_ext D A B s.pt.property
      (congrArg InducedCategory.Hom.hom (h₁.trans (hl₁ s).symm))
        (congrArg InducedCategory.Hom.hom (h₂.trans (hl₂ s).symm)))
  · exact isKummerMonoidMap_saturatedPushoutInr A.monoidMap B.monoidMap hK
  · rw [chartComparison_localChartMorphism]
    infer_instance
  · have h₁ : LocallyOfFinitePresentation (monoidSchemeMap A.monoidMap) :=
      locallyOfFinitePresentation_monoidSchemeMap _
    have : IsMulFG (localMonoid D A B) := isMulFG_saturatedPushout _ _ hK hR
    have h₂ : LocallyOfFinitePresentation (monoidSchemeMap (localInr D A B)) :=
      locallyOfFinitePresentation_monoidSchemeMap _
    have h₃ : LocallyOfFinitePresentation (chartComparison D A) := by
      refine locallyOfFinitePresentation_of_comp_of_locallyOfFiniteType
        (g := pullback.fst (schemeMap D CZ) (monoidSchemeMap A.monoidMap)) ?_ inferInstance
      have : chartComparison D A ≫ pullback.fst _ _ = f.hom.map := pullback.lift_fst _ _ _
      rwa [this]
    change LocallyOfFinitePresentation (localToTarget D A B)
    rw [localToTarget]
    infer_instance

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
