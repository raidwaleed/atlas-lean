/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.StrictStalks

/-!
# The maps of stalks of log structures are local

A section of a log structure is a unit near a geometric point if its value does not vanish
there. Hence the maps of stalks of a log morphism at geometric points send only units to units.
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

section Scheme

private theorem isUnit_ι_appTop {W : Scheme.{0}} (r : Γ(W, ⊤)) :
    IsUnit ((W.basicOpen r).ι.appTop r) := by
  have h := W.toRingedSpace.isUnit_res_basicOpen r
  have e : (W.basicOpen r).topIso.hom ((W.basicOpen r).ι.appTop r) =
      W.presheaf.map (homOfLE (W.basicOpen_le r)).op r := by
    rw [← CommRingCat.comp_apply, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom,
      ← Functor.map_comp]
    rfl
  exact (MulEquiv.isUnit_map (W.basicOpen r).topIso.commRingCatIsoToRingEquiv).mp (e ▸ h)

/- A morphism from the spectrum of a field along which a regular function pulls back to a unit
factors through the open subscheme where this function is invertible. -/
private theorem exists_lift_basicOpen {W : Scheme.{0}} (r : Γ(W, ⊤)) {Ω : Type} [Field Ω]
    (a : Spec (.of Ω) ⟶ W) (h : IsUnit (a.appTop r)) :
    ∃ a' : Spec (.of Ω) ⟶ W.basicOpen r, a' ≫ (W.basicOpen r).ι = a := by
  have hr : Set.range a ⊆ Set.range (W.basicOpen r).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hz : z ∈ a ⁻¹ᵁ W.basicOpen r := by
      rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ h]
      trivial
    exact hz
  exact ⟨IsOpenImmersion.lift _ a hr, IsOpenImmersion.lift_fac _ _ _⟩

end Scheme

variable (D : RegularSectionComparisons) {Ω : Type} [Field Ω] [IsSepClosed Ω]

include D in
/- A section whose value at a geometric point does not vanish is a unit near this point. -/
private theorem isUnit_germ_of_isUnit_value {X : LogScheme.{0}} (x : Spec (.of Ω) ⟶ X.scheme)
    {U : X.scheme.Etale} (a : (point x).fiber.obj U) (m : Sections X U)
    (h : IsUnit ((a.left : Spec (.of Ω) ⟶ U.left).appTop (value D X U m))) :
    IsUnit (germ (point x) (logSheaf X) a m) := by
  let r := value D X U m
  obtain ⟨a', ha'⟩ := exists_lift_basicOpen r a.left h
  let V : X.scheme.Etale :=
    MorphismProperty.Over.mk ⊤ ((U.left.basicOpen r).ι ≫ U.hom)
      (MorphismProperty.comp_mem _ _ _ inferInstance U.prop)
  let g : V ⟶ U := MorphismProperty.Over.homMk (U.left.basicOpen r).ι rfl
  let v : (point x).fiber.obj V := Over.homMk a' (by
    change a' ≫ (U.left.basicOpen r).ι ≫ U.hom = x
    rw [← Category.assoc, ha']
    exact Over.w a)
  have hv : (point x).fiber.map g v = a := Over.OverMorphism.ext ha'
  have hu : IsUnit ((logSheaf X).obj.map g.op m) := by
    apply isUnit_of_isUnit_value D X
    rw [value_map]
    exact isUnit_ι_appTop r
  rw [← hv, ← germ_map]
  exact hu.map (germ (point x) (logSheaf X) v).hom

include D in
/- The map of stalks of a log morphism at a geometric point is local. -/
theorem isUnit_of_isUnit_stalkHom [InverseImageTheory.{0}] {X Y : LogScheme.{0}}
    (f : EtaleLogSchemes.Hom X Y) (x : Spec (.of Ω) ⟶ X.scheme)
    (m : stalk (point (x ≫ f.map)) (logSheaf Y)) (h : IsUnit (stalkHom f x m)) : IsUnit m := by
  obtain ⟨U, a, m, rfl⟩ := exists_germ_eq (point (x ≫ f.map)) m
  let V := (etaleBaseChange f.map).obj U
  let v : (point x).fiber.obj V := geometricLift f.map x U a
  have hva : v.left ≫ projection f.map U = a.left := pullback.lift_fst _ _ _
  rw [stalkHom_germ f x a v (projection f.map U) (projection_comp_hom f.map U) hva] at h
  obtain ⟨W, g, w, hw, hu⟩ := exists_isUnit_map (point x) (logSheaf X) v _ h
  refine isUnit_germ_of_isUnit_value D _ a m ?_
  have hu' := (hu.map (value D X W)).map (w.left : Spec (.of Ω) ⟶ W.left).appTop.hom
  have e : (w.left : Spec (.of Ω) ⟶ W.left).appTop
      (value D X W ((logSheaf X).obj.map g.op (pull f (projection f.map U)
        (projection_comp_hom f.map U) m))) =
          (a.left : Spec (.of Ω) ⟶ U.left).appTop (value D Y U m) := by
    rw [value_map, value_pull]
    have hwa : (w.left ≫ g.left) ≫ projection f.map U = a.left := by
      rw [← hva, ← hw]
      rfl
    rw [← hwa, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    rfl
  exact e ▸ hu'

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
