/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashAssoc

/-!
# Smashing with two points, and unit multiples

Smashing with the pointed space of two points changes nothing (`insertTwo_isIso`). Two facts on
groups that are isomorphic to `ℤ`: if a multiple `m • b` acts bijectively on such a group, then `m`
is `1` or `-1` (`unit_multiplier`), and if an element of one acts bijectively on another, it is a
generator (`generates_of_bijective`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels
open PointedMotivicModels PointedMotivicQuotients GeneralMotivicBundleThom

variable {k : Type} [Field k]

def boolSpace : Spaces (k := k) :=
  (Functor.const _).obj ((Functor.const _).obj (ULift.{1} Bool))

def boolPoint (b : Bool) : 𝟙_ (Spaces (k := k)) ⟶ boolSpace where
  app U := { app n := ↾fun _ => ULift.up b }

def pointedTwo : PointedSpaces (k := k) := Under.mk (boolPoint false)

def other (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ) :
    vals n U pointedTwo := ULift.up true

/- Smashing with the pointed two-element presheaf recovers the original space. -/
def insertTwo (Y : PointedSpaces (k := k)) : Y ⟶ smash pointedTwo Y :=
  naturalMap (fun n U y => smashSection pointedTwo Y n U (other n U) y) (by
    intro n m U V e x
    rw [smash_eval]
    have he : e.app (pointedTwo (k := k)).right (other n U) = other m V :=
      ConcreteCategory.congr_hom (e.naturality (boolPoint true)) PUnit.unit
    rw [he]) (fun _ _ => smash_right_pt _)

instance insertTwo_isIso (Y : PointedSpaces (k := k)) : IsIso (insertTwo Y) := by
  apply pointwise_iso
  intro n U
  change Function.Bijective (smashSection pointedTwo Y n U (other n U))
  have ho : other n U ≠ pt n U pointedTwo := by intro e; cases e
  constructor
  · intro x y e
    by_cases hx : x = pt n U Y
    · by_cases hy : y = pt n U Y
      · exact hx.trans hy.symm
      exact ((smash_inj n U _ _ _ y ho hy).1 _ _ e.symm).2.symm
    exact ((smash_inj n U _ _ _ x ho hx).1 _ _ e).2
  · intro z
    by_cases hz : z = pt n U (smash pointedTwo Y)
    · exact ⟨pt n U Y, (smash_right_pt _).trans hz.symm⟩
    obtain ⟨w, y, hw, _, he⟩ := smash_nonbase n U hz
    change ULift.{1} Bool at w
    rcases w with ⟨_ | _⟩
    · exact False.elim (hw rfl)
    · exact ⟨y, he⟩

/- An additive map carrying a multiple to a generator forces a unit multiplier. -/
theorem unit_multiplier {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (e : A ≃+ ℤ) (f : B →+ (A →+ C)) (b : B) (m : ℤ)
    (hi : Function.Bijective (f (m • b))) : m = 1 ∨ m = -1 := by
  let g := (AddEquiv.ofBijective _ hi).symm.trans e
  have hu : m * g (f b (e.symm 1)) = 1 := by
    calc
      _ = g (f (m • b) (e.symm 1)) := by
        rw [map_zsmul, AddMonoidHom.smul_apply, map_zsmul, zsmul_eq_mul, Int.cast_id]
      _ = 1 := by
        change g ((AddEquiv.ofBijective _ hi) (e.symm 1)) = 1
        exact (congrArg e ((AddEquiv.ofBijective _ hi).symm_apply_apply (e.symm 1))).trans
          (e.apply_symm_apply 1)
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_, hu.symm⟩)

/- A framed operator that acts bijectively on a copy of `ℤ` must itself be
primitive if the ambient group is cyclic. -/
theorem generates_of_bijective {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (e : A ≃+ ℤ) (g : B ≃+ ℤ) (f : B →+ (A →+ C)) (b : B)
    (hi : Function.Bijective (f b)) (v : B) : ∃ m : ℤ, v = m • b := by
  have h (z : B) : g z • g.symm 1 = z := by
    apply g.injective
    rw [map_zsmul, AddEquiv.apply_symm_apply, zsmul_eq_mul, Int.cast_id, mul_one]
  have h' := unit_multiplier e f (g.symm 1) (g b) (by rw [h]; exact hi)
  rcases h' with h' | h'
  · exact ⟨g v, g.injective (by rw [map_zsmul, h', zsmul_eq_mul, Int.cast_id, mul_one])⟩
  · exact ⟨-g v, g.injective (by rw [map_zsmul, h', zsmul_eq_mul, Int.cast_id, neg_mul_neg,
      mul_one])⟩

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
