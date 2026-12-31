/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashThom
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Smash products of pointed spaces, one degree at a time

In each simplicial degree and over each smooth scheme, a smash product of pointed spaces is the
smash product of pointed sets: every element is some `x ∧ y` or the base point (`smash_cases`), and
the elements `x ∧ y` with `x` and `y` different from the base points are distinct and not the base
point (`smash_inj`). Here `vals n U R` is the set of `n`-simplices of `R` over `U`, and `pt n U R`
its base point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory (isTerminalTensorUnit)
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels PointedMotivicModels PointedMotivicQuotients
open MotivicCohomologyProducts GeneralMotivicBundleThom

variable {k : Type} [Field k] (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)

abbrev vals (R : PointedSpaces (k := k)) := (R.right.obj U).obj n

def pt (R : PointedSpaces (k := k)) : vals n U R := (R.hom.app U).app n PUnit.unit

abbrev evalAt : Spaces (k := k) ⥤ Type 1 :=
  (evaluation (SmoothScheme k)ᵒᵖ SSet.{1}).obj U ⋙ (evaluation SimplexCategoryᵒᵖ (Type 1)).obj n

theorem outside_inj {A B C D : Type 1} {i : A ⟶ B} {j : A ⟶ C} {a : B ⟶ D} {b : C ⟶ D}
    (h : IsPushout i j a b) {x : B} (hx : x ∉ Set.range i) :
    (∀ y, a x = a y → x = y) ∧ ∀ z, a x ≠ b z := by
  classical
  let f : B ⟶ ULift.{1} Bool := ↾fun y => ULift.up (decide (x = y))
  let g : C ⟶ ULift.{1} Bool := ↾fun _ => ULift.up false
  have w : i ≫ f = j ≫ g := by
    ext z
    have hn : x ≠ i z := fun e => hx ⟨z, e.symm⟩
    change decide (x = i z) = false
    simp [hn]
  have hl (y : B) : h.desc f g w (a y) = ULift.up (decide (x = y)) :=
    ConcreteCategory.congr_hom (h.inl_desc f g w) y
  have hr (z : C) : h.desc f g w (b z) = ULift.up false :=
    ConcreteCategory.congr_hom (h.inr_desc f g w) z
  constructor
  · intro y e
    have he := hl x
    rw [e, hl] at he
    simpa using he
  · intro z e
    have he := hl x
    rw [e, hr] at he
    simp at he

variable (R S : PointedSpaces (k := k))

theorem prod_fst (x : vals n U R) (y : vals n U S) :
    ((prod.fst (X := R.right) (Y := S.right)).app U).app n (productSimplex R S n U x y) = x := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  unfold productSimplex
  rw [Equiv.symm_apply_apply, Category.assoc, asIso_inv]
  let ev := (evaluation (SmoothScheme k)ᵒᵖ SSet.{1}).obj U
  change prod.lift _ _ ≫ inv (prodComparison ev _ _) ≫ ev.map prod.fst = _
  rw [inv_prodComparison_map_fst, prod.lift_fst]

theorem prod_snd (x : vals n U R) (y : vals n U S) :
    ((prod.snd (X := R.right) (Y := S.right)).app U).app n (productSimplex R S n U x y) = y := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  unfold productSimplex
  rw [Equiv.symm_apply_apply, Category.assoc, asIso_inv]
  let ev := (evaluation (SmoothScheme k)ᵒᵖ SSet.{1}).obj U
  change prod.lift _ _ ≫ inv (prodComparison ev _ _) ≫ ev.map prod.snd = _
  rw [inv_prodComparison_map_snd, prod.lift_snd]

theorem smash_cases (z : vals n U (smash R S)) :
    (∃ x y, smashSection R S n U x y = z) ∨ z = pt n U (smash R S) := by
  have h := (IsPushout.of_hasPushout (wedgeToProduct R S)
    (isTerminalTensorUnit.from (wedge R S))).map (evalAt n U)
  rcases Types.eq_or_eq_of_isPushout h z with ⟨a, ha⟩ | ⟨u, hu⟩
  · obtain ⟨x, y, rfl⟩ := productSimplex_surjective R S n U a
    exact .inl ⟨x, y, ha⟩
  · exact .inr hu.symm

theorem smash_inj (x : vals n U R) (y : vals n U S) (hx : x ≠ pt n U R) (hy : y ≠ pt n U S) :
    (∀ x' y', smashSection R S n U x y = smashSection R S n U x' y' → x = x' ∧ y = y') ∧
      smashSection R S n U x y ≠ pt n U (smash R S) := by
  have hp : productSimplex R S n U x y ∉ Set.range ((evalAt n U).map (wedgeToProduct R S)) := by
    rintro ⟨z, hz⟩
    have hw := (IsPushout.of_hasPushout R.hom S.hom).map (evalAt n U)
    rcases Types.eq_or_eq_of_isPushout hw z with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · apply hy
      have e := (prod_snd n U R S x y).symm
      rw [← hz] at e
      have w : pushout.inl R.hom S.hom ≫ wedgeToProduct R S ≫ prod.snd =
          isTerminalTensorUnit.from R.right ≫ S.hom := by simp [wedgeToProduct]
      exact e.trans (congrArg (fun f => (f.app U).app n u) w)
    · apply hx
      have e := (prod_fst n U R S x y).symm
      rw [← hz] at e
      have w : pushout.inr R.hom S.hom ≫ wedgeToProduct R S ≫ prod.fst =
          isTerminalTensorUnit.from S.right ≫ R.hom := by simp [wedgeToProduct]
      exact e.trans (congrArg (fun f => (f.app U).app n v) w)
  have h := outside_inj ((IsPushout.of_hasPushout (wedgeToProduct R S)
    (isTerminalTensorUnit.from (wedge R S))).map (evalAt n U)) hp
  refine ⟨?_, h.2 PUnit.unit⟩
  intro x' y' he
  have e := h.1 (productSimplex R S n U x' y') he
  constructor
  · rw [← prod_fst n U R S x y, e, prod_fst]
  · rw [← prod_snd n U R S x y, e, prod_snd]

theorem smash_left_pt (y : vals n U S) :
    smashSection R S n U (pt n U R) y = pt n U (smash R S) := by
  let z := ((pushout.inr R.hom S.hom).app U).app n y
  have hw : pushout.inr R.hom S.hom ≫ wedgeToProduct R S =
      prod.lift (isTerminalTensorUnit.from S.right ≫ R.hom) (𝟙 _) := by simp [wedgeToProduct]
  obtain ⟨u, v, huv⟩ := productSimplex_surjective R S n U
    (((wedgeToProduct R S).app U).app n z)
  have hu := (prod_fst n U R S u v).symm
  have hv := (prod_snd n U R S u v).symm
  rw [huv] at hu hv
  have h₁ : u = pt n U R := hu.trans (congrArg (fun f => (f.app U).app n y)
    (show pushout.inr R.hom S.hom ≫ wedgeToProduct R S ≫ prod.fst =
      isTerminalTensorUnit.from S.right ≫ R.hom by rw [← Category.assoc, hw, prod.lift_fst]))
  have h₂ : v = y := hv.trans (congrArg (fun f => (f.app U).app n y)
    (show pushout.inr R.hom S.hom ≫ wedgeToProduct R S ≫ prod.snd =
      𝟙 _ by rw [← Category.assoc, hw, prod.lift_snd]))
  rw [h₁, h₂] at huv
  unfold smashSection
  rw [huv]
  exact congrArg (fun f => (f.app U).app n z)
    (pushout.condition (f := wedgeToProduct R S) (g := isTerminalTensorUnit.from (wedge R S)))

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
