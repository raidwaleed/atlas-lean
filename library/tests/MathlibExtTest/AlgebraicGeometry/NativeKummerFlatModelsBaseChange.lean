/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Batteries.Tactic.Lint
import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange
import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.LocalCharts
import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.LocalPullback

/-!
# Tests for the base change of Kummer-flat morphisms

The hypothesis is met by the standard Kummer covers `Z ×[ℤ[P]] ℤ[Q] ⟶ Z` of a log scheme `Z`
with a global chart `P`, for instance by the ramified double cover of `Spec ℤ` that adjoins a
square root of `2`, with the log structures given by `2` and its square root.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams EtaleLogNativeCategory
open KatoChartCoefficientModels NativeKummerFlatModels
open MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange
open MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal hiding id_map
open WantedExt.AlgebraicGeometry.NativeKummerFlatModels (kummerFlatBaseChange)

namespace MathlibExtTest.AlgebraicGeometry.NativeKummerFlatModelsBaseChange

section Pullbacks

variable [InverseImageTheory.{0}] [NativeCategoryModel.{0}] (D : RegularSectionComparisons)
  [HasPullbacks FineSaturatedSchemes] {X Y Z : FineSaturatedSchemes} (f : X ⟶ Z) (g : Y ⟶ Z)

-- Base change in two steps.
example {T : FineSaturatedSchemes} (h : T ⟶ Y) (hf : IsKummerFlat D f.hom) :
    IsKummerFlat D (pullback.snd (pullback.snd f g) h).hom :=
  kummerFlatBaseChange D _ h (kummerFlatBaseChange D f g hf)

-- The underlying morphism of the projection is locally of finite presentation.
example (hf : IsKummerFlat D f.hom) :
    LocallyOfFinitePresentation (pullback.snd f g).hom.map := by
  obtain ⟨h⟩ := kummerFlatBaseChange D f g hf
  exact h.locally_finite_presentation

end Pullbacks

section StandardCover

variable (D : RegularSectionComparisons) {Z : LogScheme.{0}} (C : SmallChart Z)
  {Q : CommMonCat.{0}} (u : C.monoid →* Q)

private abbrev coverScheme : Scheme.{0} := pullback (schemeMap D C) (monoidSchemeMap u)

private def coverFunctions : liftedMonoid Q →* Γ(coverScheme D C u, ⊤) :=
  (((pullback.snd (schemeMap D C) (monoidSchemeMap u)).appTop.hom : _ →* _).comp
    (monomialHom Q)).comp (MulEquiv.ulift : ULift.{1} Q ≃* Q).toMonoidHom

private abbrev cover : LogScheme.{0} := chartLogScheme D (coverScheme D C u) (coverFunctions D C u)

private def coverSections : Q →* GlobalSections (cover D C u) :=
  (chartLogSection D _ (coverFunctions D C u)).hom.comp
    (MulEquiv.ulift.symm : Q ≃* ULift.{1} Q).toMonoidHom

private theorem coverSections_compatible (p : liftedMonoid C.monoid) :
    globalValue D (cover D C u) (liftHom ((coverSections D C u).comp u) p) =
      (pullback.fst (schemeMap D C) (monoidSchemeMap u)).appTop
        (globalValue D Z (logGenerator C p)) := by
  refine (globalValue_chartLogSection D _ (coverFunctions D C u) (ULift.up (u p.down))).trans ?_
  have e := congrArg (fun q ↦ q.appTop (monomial p.down))
    (pullback.condition (f := schemeMap D C) (g := monoidSchemeMap u))
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, monoidSchemeMap_appTop, schemeMap_appTop] at e
  exact e.symm

variable [InverseImageTheory.{0}] [NativeCategoryModel.{0}]

private def coverHom : cover D C u ⟶ Z :=
  homOfChart D (isChartOver_logGenerator C) (s := pullback.fst _ _)
    (ψ := liftHom ((coverSections D C u).comp u)) (by exact coverSections_compatible D C u)

variable (hQ : IsFineMonoid (liftedMonoid Q))

omit [InverseImageTheory.{0}] [NativeCategoryModel.{0}] in
private theorem isChartOver_coverSections : IsChartOver (liftHom (coverSections D C u)) :=
  isChartOver_chartLogSection D _ (coverFunctions D C u)

private def coverChart : SmallChart (cover D C u) :=
  smallChartOf Q hQ (coverSections D C u) (isChartOver_coverSections D C u)

omit [InverseImageTheory.{0}] [NativeCategoryModel.{0}] in
private theorem chartHom_coverChart (q : Q) :
    chartHom (coverChart D C u hQ) q = coverSections D C u q :=
  chartHom_smallChartOf Q hQ (coverSections D C u) (isChartOver_coverSections D C u) q

private def coverChartMorphism : ChartMorphism D (coverHom D C u) (coverChart D C u hQ) C :=
  chartMorphismOfGlobalPull D u fun p ↦
    (globalPull_homOfChart D (isChartOver_logGenerator C) (coverSections_compatible D C u)
      (ULift.up p)).trans (chartHom_coverChart D C u hQ (u p)).symm

/-- The chart comparison of the standard Kummer cover is an isomorphism. -/
private theorem chartComparison_cover :
    chartComparison D (coverChartMorphism D C u hQ) = 𝟙 (coverScheme D C u) := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    apply monoidScheme_hom_ext
    intro q
    refine (schemeMap_appTop D (coverChart D C u hQ) q).trans ?_
    refine (congrArg _ (chartHom_coverChart D C u hQ q)).trans ?_
    exact globalValue_chartLogSection D _ (coverFunctions D C u) (ULift.up q)

omit [InverseImageTheory.{0}] [NativeCategoryModel.{0}] in
private theorem isFineSaturated_of_smallChart {X : LogScheme.{0}} (C : SmallChart X)
    (h : HasRoots C.monoid) : X.IsFineSaturated := by
  have := isIntegralMonoid_iff.mp C.fine.1
  exact isFineSaturated_of_isChartOver (isChartOver_logGenerator C)
    ⟨C.fine, isSaturatedMonoid_of_hasRoots (hasRoots_liftedMonoid h)⟩

include hQ in
/-- The standard Kummer cover given by a chart and a Kummer homomorphism of fine saturated monoids
is Kummer-flat. -/
private theorem isKummerFlat_coverHom (hu : IsKummerMonoidMap (CommMonCat.ofHom u))
    (hC : HasRoots C.monoid) (hQ' : HasRoots Q) : IsKummerFlat D (coverHom D C u) := by
  obtain ⟨_, _⟩ := (isFineMonoid_liftedMonoid_iff _).mp C.fine
  obtain ⟨_, _⟩ := (isFineMonoid_liftedMonoid_iff _).mp hQ
  have hf : LocallyOfFinitePresentation (coverHom D C u).map := by
    have := locallyOfFinitePresentation_monoidSchemeMap u
    change LocallyOfFinitePresentation (pullback.fst (schemeMap D C) (monoidSchemeMap u))
    infer_instance
  let c : LocalChart D (coverHom D C u) :=
    { source := cover D C u
      target := Z
      sourceMap := 𝟙 _
      targetMap := 𝟙 Z
      localMap := coverHom D C u
      w := (Category.comp_id _).trans (Category.id_comp _).symm
      source_strict := isStrict_of_isIso _
      target_strict := isStrict_of_isIso _
      source_flat := by rw [Internal.id_map]; infer_instance
      source_lfp := by rw [Internal.id_map]; infer_instance
      target_flat := by rw [Internal.id_map]; infer_instance
      target_lfp := by rw [Internal.id_map]; infer_instance
      local_lfp := hf
      sourceChart := coverChart D C u hQ
      targetChart := C
      chartMap := coverChartMorphism D C u hQ
      chart_kummer := hu
      comparison_flat := by
        rw [chartComparison_cover]
        exact inferInstanceAs (Flat (𝟙 (coverScheme D C u))) }
  exact isKummerFlat_of_localCharts (isFineSaturated_of_smallChart (coverChart D C u hQ) hQ')
    (isFineSaturated_of_smallChart C hC)
    (fun x ↦ ⟨c, x, congrArg (fun q : (cover D C u).scheme ⟶ _ ↦ q x)
      (Internal.id_map (cover D C u))⟩)
    (fun z ↦ ⟨c, z, congrArg (fun q : Z.scheme ⟶ _ ↦ q z) (Internal.id_map Z)⟩)

/-- The standard Kummer cover as a fine saturated log scheme. -/
private def fineSaturatedCover (hQ' : HasRoots Q) : FineSaturatedSchemes :=
  ⟨cover D C u, isFineSaturated_of_smallChart (coverChart D C u hQ) hQ'⟩

-- Every base change of a standard Kummer cover is Kummer-flat.
example [HasPullbacks FineSaturatedSchemes] {Y Z : FineSaturatedSchemes} (C : SmallChart Z.obj)
    (u : C.monoid →* Q) (hu : IsKummerMonoidMap (CommMonCat.ofHom u)) (hC : HasRoots C.monoid)
    (hQ' : HasRoots Q) (g : Y ⟶ Z) :
    IsKummerFlat D (pullback.snd (ObjectProperty.homMk (coverHom D C u) :
      fineSaturatedCover D C u hQ hQ' ⟶ Z) g).hom :=
  kummerFlatBaseChange D _ g (isKummerFlat_coverHom D C u hQ hu hC hQ')

end StandardCover

section SquareRoot

private abbrev naturals : CommMonCat.{0} := .of (Multiplicative ℕ)

private theorem isFineMonoid_naturals : IsFineMonoid (liftedMonoid naturals) :=
  (isFineMonoid_liftedMonoid_iff _).mpr ⟨inferInstance, inferInstance⟩

private theorem hasRoots_naturals : HasRoots (Multiplicative ℕ) := by
  intro x y z n hn h
  have h' : n * x.toAdd = n * y.toAdd + z.toAdd := congrArg Multiplicative.toAdd h
  have hyx : y.toAdd ≤ x.toAdd := Nat.le_of_mul_le_mul_left (h' ▸ Nat.le_add_right _ _) hn
  exact ⟨.ofAdd (x.toAdd - y.toAdd), congrArg Multiplicative.ofAdd (Nat.add_sub_cancel' hyx).symm⟩

private theorem isKummerMonoidMap_square :
    IsKummerMonoidMap (CommMonCat.ofHom (powMonoidHom 2 : naturals →* naturals)) := by
  have h : ∀ x y : ℕ, 2 * x = 2 * y → x = y := fun _ _ ↦ Nat.eq_of_mul_eq_mul_left two_pos
  exact ⟨fun x y ↦ h x y, fun q ↦ ⟨2, two_pos, q, rfl⟩⟩

variable (D : RegularSectionComparisons)

/-- `Spec ℤ` with the log structure given by `2`. -/
private abbrev logSpecInt : LogScheme.{0} :=
  chartLogScheme D (Spec (.of ℤ)) (P := liftedMonoid naturals)
    ((powersHom Γ(Spec (.of ℤ), ⊤) 2).comp
      (MulEquiv.ulift : ULift.{1} (Multiplicative ℕ) ≃* _).toMonoidHom)

/-- The chart `n ↦ 2 ^ n` of `Spec ℤ`. -/
private def logSpecIntChart : SmallChart (logSpecInt D) :=
  smallChartOf naturals isFineMonoid_naturals
    ((chartLogSection D (Spec (.of ℤ)) _).hom.comp (MulEquiv.ulift.symm : _ ≃* _).toMonoidHom)
    (isChartOver_chartLogSection D _ _)

-- Adjoining a square root of `2` to `ℤ` gives a Kummer-flat morphism of log schemes.
example [InverseImageTheory.{0}] [NativeCategoryModel.{0}] :
    IsKummerFlat D (coverHom D (logSpecIntChart D) (powMonoidHom 2 : naturals →* naturals)) :=
  isKummerFlat_coverHom D _ _ isFineMonoid_naturals isKummerMonoidMap_square hasRoots_naturals
    hasRoots_naturals

end SquareRoot

end MathlibExtTest.AlgebraicGeometry.NativeKummerFlatModelsBaseChange

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange
