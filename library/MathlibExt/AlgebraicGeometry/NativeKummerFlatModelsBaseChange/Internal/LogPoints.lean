/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.SheafCharts
public import MathlibExt.AlgebraicGeometry.EtaleLogSchemes
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Over

/-!
# Log structures at the points of a site and of its slices

The units of a log structure satisfy the conditions of `UnitPart`, on the site and on every
slice of it. The geometric points of a scheme detect the covering sieves of its small étale
site, and the points above an étale neighbourhood detect those of the slice.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.LogStructures

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

section Site

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)

/- The units of a log structure. -/
theorem unitPart {O : RingSheaf J} (L : LogStructure J O) :
    UnitPart (alpha J L) (unitInclusion J O) (unitMap J L) where
  fac := unitMap_alpha J L
  isUnit U t := @Group.isUnit ((ringMonoids J O).obj.obj U)ˣ _ t
  injective U := Units.val_injective
  exists_eq U r hr := ⟨hr.unit, rfl⟩
  eq_of_eq U m t h := by
    let : IsIso (unitRestriction J L.obj) := L.property
    have hp := (((IsPullback.of_hasPullback (alpha J L) (unitInclusion J O)).map
      (sheafToPresheaf J CommMonCat.{1})).app U).map (forget CommMonCat.{1})
    obtain ⟨k, hk, hk'⟩ := Types.exists_of_isPullback hp m t h
    have he : unitRestriction J L.obj ≫ unitMap J L =
        pullback.fst (alpha J L) (unitInclusion J O) := by
      change unitRestriction J L.obj ≫ inv (unitRestriction J L.obj) ≫ _ = _
      rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    rw [← hk, ← hk']
    exact (ConcreteCategory.congr_hom (congrArg (fun q ↦ q.hom.app U) he) k).symm

/- The unit part of a sheaf restricts to a slice. -/
theorem UnitPart.over {J : GrothendieckTopology C} {M O G : Sheaf J CommMonCat.{1}} {α : M ⟶ O}
    {ι : G ⟶ O} {υ : G ⟶ M} (h : UnitPart α ι υ) (U : C) :
    UnitPart ((J.overPullback CommMonCat U).map α) ((J.overPullback CommMonCat U).map ι)
      ((J.overPullback CommMonCat U).map υ) where
  fac := by rw [← Functor.map_comp, h.fac]
  isUnit V t := h.isUnit (op V.unop.left) t
  injective V := h.injective (op V.unop.left)
  exists_eq V r hr := h.exists_eq (op V.unop.left) r hr
  eq_of_eq V m t e := h.eq_of_eq (op V.unop.left) m t e

/- The points of a slice above the points of a family. -/
def overPoints {J : GrothendieckTopology C} (P : GrothendieckTopology.Point.{0} J → Prop) (U : C) :
    GrothendieckTopology.Point.{0} (J.over U) → Prop :=
  fun Ψ ↦ ∃ Φ, P Φ ∧ ∃ u : Φ.fiber.obj U, Ψ = Φ.over u

theorem DetectsCovers.over {J : GrothendieckTopology C}
    {P : GrothendieckTopology.Point.{0} J → Prop} (hP : DetectsCovers P) (U : C) :
    DetectsCovers (overPoints P U) := by
  intro Y S hS
  rw [GrothendieckTopology.mem_over_iff]
  apply hP
  intro Φ hΦ v
  obtain ⟨Z, g, hg, z, hz⟩ := hS (Φ.over (Φ.fiber.map Y.hom v)) ⟨Φ, hΦ, _, rfl⟩
    ⟨v, by rw [FunctorToTypes.mem_fromOverSubfunctor_iff]⟩
  exact ⟨Z.left, g.left, ⟨Z, g, 𝟙 _, hg, by simp⟩, z.1, congrArg Subtype.val hz⟩

end Site

/- The geometric points of the small étale site of a scheme. -/
def IsGeometricPoint (X : Scheme.{0}) (Φ : X.smallEtaleTopology.Point.{0}) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : IsSepClosed Ω) (x : Spec (.of Ω) ⟶ X),
    Φ = Scheme.pointSmallEtale x

/- The geometric points of a scheme detect the covering sieves of its small étale site. -/
theorem detectsCovers_isGeometricPoint (X : Scheme.{0}) : DetectsCovers (IsGeometricPoint X) := by
  intro U S hS
  obtain ⟨ι, V, g, rfl⟩ := S.exists_eq_ofArrows
  refine ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale'
    X).jointly_reflect_ofArrows_mem_of_small g).mpr ?_
  rintro ⟨_, ⟨s⟩⟩ u
  obtain ⟨W, _, ⟨_, b, _, ⟨i⟩, rfl⟩, w, hw⟩ := hS _ ⟨_, _, _, _, rfl⟩ u
  refine ⟨i, (Scheme.pointSmallEtale _).fiber.map b w, ?_⟩
  rw [Functor.map_comp] at hw
  exact hw

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
