/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.KummerStalks
import MathlibExt.AlgebraicGeometry.LocallyOfFinitePresentationOfCompFlat

/-!
# Kummer-flat morphisms from local charts

A log morphism of fine saturated log schemes is Kummer-flat if every point of its source and every
point of its target lies in the image of a strict neighbourhood, flat and locally of finite
presentation, on which the morphism is locally of finite presentation and has a Kummer chart with
flat chart comparison.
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

variable [InverseImageTheory.{0}] [N : NativeCategoryModel.{0}] (D : RegularSectionComparisons)
  {X Y : LogScheme.{0}}

/- A Kummer chart with flat chart comparison of a log morphism, on strict neighbourhoods of the
source and the target that are flat and locally of finite presentation. The morphism between the
neighbourhoods is also locally of finite presentation. -/
structure LocalChart (f : X ⟶ Y) where
  source : LogScheme.{0}
  target : LogScheme.{0}
  sourceMap : source ⟶ X
  targetMap : target ⟶ Y
  localMap : source ⟶ target
  w : localMap ≫ targetMap = sourceMap ≫ f
  source_strict : IsStrict sourceMap
  target_strict : IsStrict targetMap
  source_flat : Flat sourceMap.map
  source_lfp : LocallyOfFinitePresentation sourceMap.map
  target_flat : Flat targetMap.map
  target_lfp : LocallyOfFinitePresentation targetMap.map
  local_lfp : LocallyOfFinitePresentation localMap.map
  sourceChart : SmallChart source
  targetChart : SmallChart target
  chartMap : ChartMorphism D localMap sourceChart targetChart
  chart_kummer : IsKummerMonoidMap (CommMonCat.ofHom chartMap.monoidMap)
  comparison_flat : Flat (chartComparison D chartMap)

variable {D} {f : X ⟶ Y}

/- The underlying morphism is locally of finite presentation if local charts cover the source. -/
private theorem locallyOfFinitePresentation_of_localCharts (c : X.scheme → LocalChart D f)
    (hc : ∀ x, ∃ v : (c x).source.scheme, (c x).sourceMap.map v = x) :
    LocallyOfFinitePresentation f.map := by
  let π : ∐ (fun x ↦ (c x).source.scheme) ⟶ X.scheme := Sigma.desc fun x ↦ (c x).sourceMap.map
  have : ∀ x, Flat (c x).sourceMap.map := fun x ↦ (c x).source_flat
  have : ∀ x, LocallyOfFinitePresentation (c x).sourceMap.map := fun x ↦ (c x).source_lfp
  have h₁ : Flat π := IsZariskiLocalAtSource.sigmaDesc fun x ↦ (c x).source_flat
  have h₂ : LocallyOfFinitePresentation π :=
    @IsZariskiLocalAtSource.sigmaDesc _
      (HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation))
      _ _ _ _ _ (fun x ↦ (c x).source_lfp)
  have h₃ : Surjective π := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨v, hv⟩ := hc x
    refine ⟨Sigma.ι (fun x ↦ (c x).source.scheme) x v, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hv]
  have h₄ : LocallyOfFinitePresentation (π ≫ f.map) := by
    have e : π ≫ f.map = Sigma.desc fun x ↦ (c x).sourceMap.map ≫ f.map := by
      apply Sigma.hom_ext
      intro x
      rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    rw [e]
    refine @IsZariskiLocalAtSource.sigmaDesc _
      (HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation))
      _ _ _ _ _ fun x ↦ ?_
    rw [← comp_map, ← (c x).w, comp_map]
    have := (c x).local_lfp
    have := (c x).target_lfp
    infer_instance
  exact LocallyOfFinitePresentation.of_comp_of_flat_of_surjective π f.map

/- A morphism with local charts at all points of the source and the target is Kummer-flat. -/
theorem isKummerFlat_of_localCharts (hX : X.IsFineSaturated) (hY : Y.IsFineSaturated)
    (hs : ∀ x : X.scheme, ∃ (c : LocalChart D f) (v : c.source.scheme), c.sourceMap.map v = x)
    (ht : ∀ y : Y.scheme, ∃ (c : LocalChart D f) (t : c.target.scheme), c.targetMap.map t = y) :
    IsKummerFlat D f := by
  choose cs hcs using hs
  choose ct hct using ht
  let c : X.scheme ⊕ Y.scheme → LocalChart D f := Sum.elim cs ct
  refine ⟨{
    source_fs := hX
    target_fs := hY
    locally_finite_presentation := locallyOfFinitePresentation_of_localCharts cs hcs
    log_flat :=
      { index := X.scheme ⊕ Y.scheme
        source := fun i ↦ (c i).source
        target := fun i ↦ (c i).target
        sourceMap := fun i ↦ (c i).sourceMap
        targetMap := fun i ↦ (c i).targetMap
        localMap := fun i ↦ (c i).localMap
        source_flat := fun i ↦ (c i).source_flat
        source_lfp := fun i ↦ (c i).source_lfp
        target_flat := fun i ↦ (c i).target_flat
        target_lfp := fun i ↦ (c i).target_lfp
        source_cover := fun x ↦ ⟨.inl x, hcs x⟩
        target_cover := fun y ↦ ⟨.inr y, hct y⟩
        source_strict := fun i ↦ (c i).source_strict
        target_strict := fun i ↦ (c i).target_strict
        log_square := fun i ↦ ((nonempty_square_iff _ _ _ _).mpr (c i).w.symm).some
        sourceChart := fun i ↦ (c i).sourceChart
        targetChart := fun i ↦ (c i).targetChart
        chartMap := fun i ↦ (c i).chartMap
        chart_kummer := fun i ↦ (c i).chart_kummer
        comparison_flat := fun i ↦ (c i).comparison_flat }
    stalks :=
      { maps := fun Ω _ _ x ↦ geometricGhostMap X Y f Ω x
        kummer := fun Ω _ _ x ↦ ?_ } }⟩
  obtain ⟨v, hv⟩ := hcs (x default)
  exact isKummerMonoidMap_of_exists D f (cs (x default)).w (cs (x default)).source_strict
    (cs (x default)).target_strict hY (cs (x default)).chartMap (cs (x default)).chart_kummer x v hv

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
