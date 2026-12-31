/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.InverseStalk
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.Logification

/-!
# Strictness on geometric stalks

A log morphism induces maps from the stalks of the log structure of the target to those of the
source. The morphism is strict if and only if all these maps are chart maps.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry EtaleLogNativeCategory
open KatoChartCoefficientModels GeometricLogGhosts

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

variable [InverseImageTheory.{0}] {X Y Z : LogScheme.{0}} (f : EtaleLogSchemes.Hom X Y)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme)

/- The map of stalks of log structures induced by a log morphism. -/
def stalkHom : stalk (point (x ≫ f.map)) (logSheaf Y) ⟶ stalk (point x) (logSheaf X) :=
  inverseStalk f.map x (logSheaf Y) ≫ stalkMap (point x) (inverseImageMap f)

theorem stalkHom_germ_lift {U : Y.scheme.Etale} (a : (point (x ≫ f.map)).fiber.obj U)
    (m : Sections Y U) :
    stalkHom f x (germ (point (x ≫ f.map)) (logSheaf Y) a m) =
      germ (point x) (logSheaf X) (geometricLift f.map x U a)
        ((monoidSharp f).hom.app (op U) m) := by
  have h₁ := ConcreteCategory.congr_hom (germ_inverseStalk f.map x (logSheaf Y) U a) m
  refine (congrArg (stalkMap (point x) (inverseImageMap f)) h₁).trans ?_
  refine (stalkMap_germ (point x) (inverseImageMap f) (geometricLift f.map x U a) _).trans ?_
  refine congrArg (germ (point x) (logSheaf X) (geometricLift f.map x U a)) ?_
  have h₂ := homEquiv_inverseImageMap f
  rw [Adjunction.homEquiv_unit] at h₂
  exact ConcreteCategory.congr_hom (congrArg (fun q ↦ q.hom.app (op U)) h₂) m

/- The map of stalks on germs, for any map of étale neighbourhoods over `f`. -/
theorem stalkHom_germ {U : Y.scheme.Etale} {V : X.scheme.Etale}
    (a : (point (x ≫ f.map)).fiber.obj U) (v : (point x).fiber.obj V) (c : V.left ⟶ U.left)
    (hc : c ≫ U.hom = V.hom ≫ f.map) (h : v.left ≫ c = a.left) (m : Sections Y U) :
    stalkHom f x (germ (point (x ≫ f.map)) (logSheaf Y) a m) =
      germ (point x) (logSheaf X) v (pull f c hc m) := by
  rw [stalkHom_germ_lift]
  have hv : (point x).fiber.map (liftEtale f.map c hc) v = geometricLift f.map x U a := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (v.left ≫ ·) (liftEtale_projection f.map c hc)).trans ?_
      exact h.trans (pullback.lift_fst _ _ _).symm
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (v.left ≫ ·) (MorphismProperty.Over.w (liftEtale f.map c hc))).trans ?_
      exact (Over.w v).trans (pullback.lift_snd _ _ _).symm
  rw [← hv]
  exact (germ_map (point x) (logSheaf X) (liftEtale f.map c hc) v _).symm

/- A log morphism is strict if and only if it induces chart maps on all geometric stalks. -/
theorem isStrict_iff_isChartMap : IsStrict f ↔ ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X.scheme), IsChartMap (stalkHom f x).hom := by
  rw [isStrict_iff_generates]
  constructor
  · intro h Ω _ _ x
    exact (isChartMap_of_isPushout _ (unitPart _ X.log) h (point x)).comp_bijective
      (ConcreteCategory.bijective_of_isIso (inverseStalk f.map x (logSheaf Y)))
  · intro h
    refine isPushout_of_isChartMap (detectsCovers_isGeometricPoint X.scheme) _ rfl
      (unitPart _ X.log) ?_
    rintro Φ ⟨Ω, _, _, x, rfl⟩
    exact .of_comp_bijective
      (ConcreteCategory.bijective_of_isIso (inverseStalk f.map x (logSheaf Y))) (h Ω x)

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
