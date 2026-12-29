/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeAlgebraicSpaceSite
public import MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
import MathlibExt.AlgebraicGeometry.SmallEtaleSubcanonical
import Mathlib.CategoryTheory.Sites.PreservesLimits

/-!
# Restricting the small étale site of a space to a chart

For any étale chart of a source space, composition sends étale scheme tests over the
chart to charts of the same space. This functor is continuous and cocontinuous for the
two small étale topologies. We check covers on underlying schemes and lift pullback
squares of scheme tests to pullback squares of charts.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.SpaceChartRestrictionSystem

set_option backward.isDefEq.respectTransparency false

variable {X : SourceSpace.{u}}

variable (U : EtaleChart X)

/-- For a chart `U` of a source space `X`, send a scheme étale over `U.scheme` to
the chart given by composing with `U.map`, keeping the underlying scheme maps.
Representability and étaleness follow by pullback pasting with `IsPullback.paste_vert`. -/
@[expose] public def reindex : U.scheme.Etale ⥤ EtaleChart X where
  obj Z := ⟨Z.left, represented.map Z.hom ≫ U.map, etale_comp_chart U Z.hom⟩
  map h := ⟨h.left, by
    rw [← Category.assoc, ← Functor.map_comp, show h.left ≫ _ = _ from h.w]
    simp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- For any étale chart `U` of a source space `X` and any étale test over `U.scheme`,
a covering sieve on the resulting chart of `X` pulls back to a covering sieve on the test.
The two forgetful functors on the scheme side lift covers by `isCocontinuous_comp`. -/
public instance reindex_isCocontinuous :
    (reindex U).IsCocontinuous U.scheme.smallEtaleTopology (smallEtaleTopology X) where
  cover_lift {Z S} hS := by
    have : (reindex U ⋙ chartForget X).IsCocontinuous U.scheme.smallEtaleTopology
        Scheme.etaleTopology :=
      isCocontinuous_comp (Scheme.Etale.forget U.scheme) (Over.forget U.scheme)
        ((Scheme.Etale.forget U.scheme).restrictedTopology (Scheme.etaleTopology.over U.scheme))
        (Scheme.etaleTopology.over U.scheme)
    have hc := (CoverPreserving.of_isContinuous (chartForget X)
      ((chartForget X).inducedTopology Scheme.etaleTopology) Scheme.etaleTopology).cover_preserve hS
    refine U.scheme.smallEtaleTopology.superset_covering ?_
      ((reindex U ⋙ chartForget X).cover_lift _ _ (U := Z) hc)
    exact fun _ f hf => (map_mem_iff S ((reindex U).map f)).mp hf

private lemma chart_isPullback {P Y Z W : EtaleChart X} {p : P ⟶ Y} {q : P ⟶ Z}
    {f : Y ⟶ W} {g : Z ⟶ W}
    (h : IsPullback p.schemeMap q.schemeMap f.schemeMap g.schemeMap) :
    IsPullback p q f g := by
  have eq : p ≫ f = q ≫ g := chart_ext h.w
  have w (s : PullbackCone f g) :
      s.fst.schemeMap ≫ f.schemeMap = s.snd.schemeMap ≫ g.schemeMap :=
    (chartForget X).congr_map s.condition
  let lift (s : PullbackCone f g) : s.pt ⟶ P :=
    ⟨h.lift _ _ (w s), by
      rw [← p.commutes, ← Category.assoc, ← Functor.map_comp, h.lift_fst, s.fst.commutes]⟩
  refine IsPullback.of_isLimit' ⟨eq⟩ (PullbackCone.IsLimit.mk eq lift
    (fun s => chart_ext (h.lift_fst _ _ (w s))) (fun s => chart_ext (h.lift_snd _ _ (w s))) ?_)
  intro s m h₁ h₂
  apply chart_ext
  apply h.hom_ext
  · exact ((chartForget X).congr_map h₁).trans (h.lift_fst _ _ (w s)).symm
  · exact ((chartForget X).congr_map h₂).trans (h.lift_snd _ _ (w s)).symm

/-- For any étale chart `U` of a source space `X`, reindexing from the small étale site of
`U.scheme` to the chart site of `X` is continuous.
We apply `Functor.PreservesOneHypercovers.of_coverPreserving` using scheme pullbacks. -/
public instance reindex_isContinuous :
    (reindex U).IsContinuous U.scheme.smallEtaleTopology (smallEtaleTopology X) := by
  have : PreservesLimitsOfShape WalkingCospan (reindex U) := by
    apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
    intro Y Z W f g _
    have h := IsPullback.of_hasPullback f g
    refine ⟨_, _, _, h, chart_isPullback ?_⟩
    exact h.map (Scheme.Etale.forget U.scheme ⋙ Over.forget U.scheme)
  suffices (reindex U).PreservesOneHypercovers.{u + 1} U.scheme.smallEtaleTopology
      (smallEtaleTopology X) from Functor.isContinuous_of_preservesOneHypercovers.{u + 1} _ _ _
  apply Functor.PreservesOneHypercovers.of_coverPreserving
  constructor
  intro Z S hS
  apply chart_cover_of_pushforward
  rw [← Sieve.functorPushforward_comp]
  exact (CoverPreserving.of_isContinuous (Scheme.Etale.forget U.scheme ⋙ Over.forget U.scheme)
    U.scheme.smallEtaleTopology Scheme.etaleTopology).cover_preserve hS

end MathlibExt.AlgebraicGeometry.SpaceChartRestrictionSystem
