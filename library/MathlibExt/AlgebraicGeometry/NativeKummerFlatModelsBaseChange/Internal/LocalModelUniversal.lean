/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.LocalModel

/-!
# The universal property of the local model

The local model of `LocalModel` represents pairs of log morphisms from a fine saturated log
scheme to `X` and `T` with the same composite to `Z`.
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
  {X Z T : LogScheme.{0}} {f : X ⟶ Z} {h : T ⟶ Z}
  {CX : SmallChart X} {CZ : SmallChart Z} {CT : SmallChart T}
  (A : ChartMorphism D f CX CZ) (B : ChartMorphism D h CT CZ)

/- The projection of the local model to `X`, in the category of log schemes. -/
abbrev localFst : localLog D A B ⟶ X := localToSourceHom D A B

/- The projection of the local model to `T`, in the category of log schemes. -/
abbrev localSnd : localLog D A B ⟶ T := localToTargetHom D A B

theorem local_condition : localFst D A B ≫ f = localSnd D A B ≫ h := by
  refine hom_ext_of_isChartOver D (isChartOver_logGenerator CZ) ?_ ?_
  · rw [comp_map, comp_map]
    exact localScheme_fst_map D A B
  · rintro ⟨p⟩
    change globalPull (localFst D A B ≫ f) (chartHom CZ p) =
      globalPull (localSnd D A B ≫ h) (chartHom CZ p)
    rw [globalPull_comp, globalPull_comp, chartMorphism_globalPull D A,
      chartMorphism_globalPull D B, globalPull_localToSourceHom, globalPull_localToTargetHom]
    exact congrArg (localSections D A B) (saturatedPushout_condition A.monoidMap B.monoidMap p)

section Lift

variable {G : LogScheme.{0}} (hG : G.IsFineSaturated)

include hG in
/- Two log morphisms with the same composite to `Z` lift to the local model. -/
theorem exists_local_lift (x : G ⟶ X) (t : G ⟶ T) (e : x ≫ f = t ≫ h) :
    ∃ c : G ⟶ localLog D A B, c ≫ localFst D A B = x ∧ c ≫ localSnd D A B = t := by
  have := isCancelMul_sections hG (identityEtale G.scheme)
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_saturatedPushout_desc A.monoidMap B.monoidMap
    (α := (globalPull x).comp (chartHom CX)) (β := (globalPull t).comp (chartHom CT))
    (hasRoots_sections hG (identityEtale G.scheme)) (fun p ↦ by
      change globalPull x (chartHom CX (A.monoidMap p)) =
        globalPull t (chartHom CT (B.monoidMap p))
      rw [← chartMorphism_globalPull D A, ← chartMorphism_globalPull D B, ← globalPull_comp,
        ← globalPull_comp, e])
  have hσ₁' (q) : σ (localInl D A B q) = globalPull x (chartHom CX q) := DFunLike.congr_fun hσ₁ q
  have hσ₂' (r) : σ (localInr D A B r) = globalPull t (chartHom CT r) := DFunLike.congr_fun hσ₂ r
  let σ' : localMonoid D A B →* GlobalSections G := σ
  let s₀ : G.scheme ⟶ monoidScheme (localMonoid D A B) :=
    toMonoidScheme ((globalValue D G).comp σ')
  have hs₀ (s) : s₀.appTop (monomial s) = globalValue D G (σ' s) := toMonoidScheme_appTop _ s
  have hT : t.map ≫ schemeMap D CT = s₀ ≫ monoidSchemeMap (localInr D A B) := by
    apply monoidScheme_hom_ext
    intro r
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, schemeMap_appTop, monoidSchemeMap_appTop, hs₀,
      ← globalValue_globalPull]
    exact congrArg _ (hσ₂' r).symm
  have hX : x.map ≫ schemeMap D CX = s₀ ≫ monoidSchemeMap (localInl D A B) := by
    apply monoidScheme_hom_ext
    intro q
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, schemeMap_appTop, monoidSchemeMap_appTop, hs₀,
      ← globalValue_globalPull]
    exact congrArg _ (hσ₁' q).symm
  let s₁ : G.scheme ⟶ targetScheme D A B := pullback.lift t.map s₀ hT
  have h₁ : s₁ ≫ pullback.fst _ _ = t.map := pullback.lift_fst _ _ _
  have h₂ : s₁ ≫ pullback.snd _ _ = s₀ := pullback.lift_snd _ _ _
  have hc : x.map ≫ chartComparison D A = s₁ ≫ toComparisonTarget D A B := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, toComparisonTarget_fst, ← Category.assoc s₁, h₁,
        ← comp_map, ← e, comp_map]
      exact congrArg (x.map ≫ ·) (pullback.lift_fst _ _ _)
    · rw [Category.assoc, Category.assoc, toComparisonTarget_snd, ← Category.assoc s₁, h₂, ← hX]
      exact congrArg (x.map ≫ ·) (pullback.lift_snd _ _ _)
  let s₂ : G.scheme ⟶ localScheme D A B := pullback.lift x.map s₁ hc
  have h₃ : s₂ ≫ pullback.fst _ _ = x.map := pullback.lift_fst _ _ _
  have h₄ : s₂ ≫ pullback.snd _ _ = s₁ := pullback.lift_snd _ _ _
  have h₅ : s₂ ≫ localToMonoidScheme D A B = s₀ := by
    rw [localToMonoidScheme, ← Category.assoc, h₄, h₂]
  have h₆ : s₂ ≫ localToTarget D A B = t.map := by
    rw [localToTarget, ← Category.assoc, h₄, h₁]
  have hψ (p : liftedMonoid (localMonoid D A B)) : globalValue D G (liftHom σ' p) =
      s₂.appTop (globalValue D (localLog D A B) (liftHom (localSections D A B) p)) := by
    refine (hs₀ p.down).symm.trans ?_
    refine Eq.trans ?_ (congrArg s₂.appTop (globalValue_localSections D A B p.down)).symm
    rw [← h₅]
    exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop s₂ (localToMonoidScheme D A B)) _
  let c : G ⟶ localLog D A B := homOfChart D (isChartOver_localSections D A B) hψ
  have hc' (s) : globalPull c (localSections D A B s) = σ' s :=
    globalPull_homOfChart D (isChartOver_localSections D A B) hψ (ULift.up s)
  refine ⟨c, ?_, ?_⟩
  · refine hom_ext_of_isChartOver D (isChartOver_logGenerator CX) ?_ ?_
    · rw [comp_map]
      exact h₃
    · rintro ⟨q⟩
      change globalPull (c ≫ localFst D A B) (chartHom CX q) = globalPull x (chartHom CX q)
      rw [globalPull_comp, globalPull_localToSourceHom, hc']
      exact hσ₁' q
  · refine hom_ext_of_isChartOver D (isChartOver_logGenerator CT) ?_ ?_
    · rw [comp_map]
      exact h₆
    · rintro ⟨r⟩
      change globalPull (c ≫ localSnd D A B) (chartHom CT r) = globalPull t (chartHom CT r)
      rw [globalPull_comp, globalPull_localToTargetHom, hc']
      exact hσ₂' r

include hG in
/- A log morphism from a fine saturated log scheme to the local model is determined by its two
projections. -/
theorem local_hom_ext {c c' : G ⟶ localLog D A B} (h₁ : c ≫ localFst D A B = c' ≫ localFst D A B)
    (h₂ : c ≫ localSnd D A B = c' ≫ localSnd D A B) : c = c' := by
  have := isCancelMul_sections hG (identityEtale G.scheme)
  have key : (globalPull c).comp (localSections D A B) =
      (globalPull c').comp (localSections D A B) := by
    refine saturatedPushout_hom_ext A.monoidMap B.monoidMap (fun q ↦ ?_) (fun r ↦ ?_)
    · change globalPull c (localSections D A B (localInl D A B q)) =
        globalPull c' (localSections D A B (localInl D A B q))
      rw [← globalPull_localToSourceHom, ← globalPull_comp, ← globalPull_comp]
      exact congrArg (fun a : G ⟶ X ↦ globalPull a (chartHom CX q)) h₁
    · change globalPull c (localSections D A B (localInr D A B r)) =
        globalPull c' (localSections D A B (localInr D A B r))
      rw [← globalPull_localToTargetHom, ← globalPull_comp, ← globalPull_comp]
      exact congrArg (fun a : G ⟶ T ↦ globalPull a (chartHom CT r)) h₂
  have key' (s) : globalPull c (localSections D A B s) = globalPull c' (localSections D A B s) :=
    DFunLike.congr_fun key s
  have m₁ := congrArg EtaleLogSchemes.Hom.map h₁
  have m₂ := congrArg EtaleLogSchemes.Hom.map h₂
  rw [comp_map, comp_map] at m₁ m₂
  refine hom_ext_of_isChartOver D (isChartOver_localSections D A B) ?_ (fun p ↦ key' p.down)
  refine pullback.hom_ext m₁ (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc]
    exact m₂
  · apply monoidScheme_hom_ext
    intro s
    have e (a : G ⟶ localLog D A B) :
        ((a.map ≫ pullback.snd _ _) ≫ pullback.snd _ _).appTop (monomial s) =
          globalValue D G (globalPull a (localSections D A B s)) := by
      rw [globalValue_globalPull, globalValue_localSections, Category.assoc,
        Scheme.Hom.comp_appTop]
      rfl
    exact (e c).trans ((congrArg _ (key' s)).trans (e c').symm)

end Lift

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
