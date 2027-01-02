/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.ChartRefinement
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.SmallCharts
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.StrictPullback
import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.Group.Submonoid.Finsupp

/-!
# Saturated charts of a morphism to a log scheme with a chart

Let `h : Y ⟶ Z` be a log morphism from a fine saturated log scheme to a log scheme with a small
chart. Every point of `Y` has a strict étale neighbourhood with a saturated small chart that
receives the chart of `Z`.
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

section Monoids

private theorem small_of_isMulFG (R : Type*) [CommMonoid R] [IsMulFG R] : Small.{0} R := by
  obtain ⟨F, hF⟩ := Monoid.exists_of_isMulFG R
  have hs : Function.Surjective fun a : F → ℕ ↦ ∏ i : F, (i : R) ^ a i := fun r ↦ by
    obtain ⟨a, ha⟩ := Submonoid.mem_closure_finset'.mp (hF ▸ Submonoid.mem_top r)
    exact ⟨a, ha.symm⟩
  have := hs.countable
  infer_instance

private theorem HasRoots.of_mulEquiv {R S : Type*} [CommMonoid R] [CommMonoid S] (e : S ≃* R)
    (h : HasRoots R) : HasRoots S := by
  intro x y z n hn hx
  obtain ⟨w, hw⟩ := h (e x) (e y) (e z) n hn (by rw [← map_pow, hx, map_mul, map_pow])
  exact ⟨e.symm w, e.injective (by rw [map_mul, e.apply_symm_apply, hw])⟩

end Monoids

variable [InverseImageTheory.{0}] [N : NativeCategoryModel.{0}] (D : RegularSectionComparisons)

/- Every point of a fine saturated log scheme over a log scheme with a chart has a strict étale
neighbourhood with a saturated chart of the morphism. -/
theorem exists_target_chart {Y Z : LogScheme.{0}} (hY : Y.IsFineSaturated) (h : Y ⟶ Z)
    (CZ : SmallChart Z) (y : Y.scheme) :
    ∃ (T : LogScheme.{0}) (s : T ⟶ Y) (CT : SmallChart T) (_ : ChartMorphism D (s ≫ h) CT CZ),
      IsStrict s ∧ Etale s.map ∧ HasRoots CT.monoid ∧ ∃ t : T.scheme, s.map t = y := by
  obtain ⟨_, _⟩ := (isFineMonoid_liftedMonoid_iff _).mp CZ.fine
  let Ω := SeparableClosure (Y.scheme.residueField y)
  let t : Spec (.of Ω) ⟶ Y.scheme := (Scheme.SpecToEquivOfField Ω Y.scheme).symm
    ⟨y, CommRingCat.ofHom (algebraMap (Y.scheme.residueField y) _)⟩
  have ht : t default = y := by simp [t]
  obtain ⟨U, u, R, hR, hR', hχ, hφ⟩ :=
    exists_chart_refinement t hY ((globalPull h).comp (chartHom CZ))
  let T : LogScheme.{0} := strictLift Y U.hom
  let s : T ⟶ Y := strictLiftHom Y U.hom
  have hs : IsStrict s := isStrict_strictLiftHom Y U.hom
  let c : (identityEtale T.scheme).left ⟶ U.left := 𝟙 U.left
  have hc : c ≫ U.hom = (identityEtale T.scheme).hom ≫ s.map := rfl
  let ψ : R →* GlobalSections T :=
    (pull s (V := identityEtale T.scheme) (U := U) c hc).comp R.subtype
  have hψ : IsChartOver (P := .of R) (CommMonCat.ofHom ψ) := hφ.pull hs c hc
  have : Small.{0} R := small_of_isMulFG R
  have := isCancelMul_sections hY U
  let R' : CommMonCat.{0} := .of (Shrink.{0} R)
  let e : R' ≃* R := Shrink.mulEquiv
  let φ : R' →* GlobalSections T := ψ.comp e.toMonoidHom
  have hφ' : IsChartOver (liftHom φ) := by
    intro Ω' _ _ x v
    exact (hψ Ω' x v).comp_bijective (e := ((MulEquiv.ulift : ULift.{1} R' ≃* R').trans
      e).toMonoidHom) (MulEquiv.bijective _)
  have hF : IsFineMonoid (liftedMonoid R') :=
    (isFineMonoid_liftedMonoid_iff _).mpr ⟨e.injective.isCancelMul _ e.map_mul,
      IsMulFG.of_surjective e.symm.toMonoidHom e.symm.surjective⟩
  let CT : SmallChart T := smallChartOf R' hF φ hφ'
  let a : CZ.monoid →* R' := e.symm.toMonoidHom.comp
    (((((logSheaf Y).obj.map (toIdentity U).op).hom.comp
      ((globalPull h).comp (chartHom CZ)))).codRestrict R hχ)
  refine ⟨T, s, CT, chartMorphismOfGlobalPull D a fun p ↦ ?_, hs, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (chartHom_smallChartOf R' hF φ hφ' (a p)).symm
    have h₁ : φ (a p) = pull s (V := identityEtale T.scheme) (U := U) c hc
        ((logSheaf Y).obj.map (toIdentity U).op (globalPull h (chartHom CZ p))) := by
      change pull s (V := identityEtale T.scheme) (U := U) c hc (e (e.symm _) : R) = _
      rw [e.apply_symm_apply]
      rfl
    rw [h₁, globalPull_comp]
    refine Eq.trans ?_ (pull_map_toIdentity s (W := identityEtale T.scheme) (V := U) c hc _).symm
    have h₂ : toIdentity (identityEtale T.scheme) = 𝟙 _ := hom_identityEtale_ext _ _
    rw [h₂]
    exact (ConcreteCategory.congr_hom ((logSheaf T).obj.map_id _) _).symm
  · exact U.prop
  · exact hR'.of_mulEquiv e
  · let u' : Spec (.of Ω) ⟶ U.left := u.left
    refine ⟨u' default, ?_⟩
    have hu : u' ≫ U.hom = t := Over.w u
    exact (congrArg (fun q : Spec (.of Ω) ⟶ Y.scheme ↦ q default) hu).trans ht

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
