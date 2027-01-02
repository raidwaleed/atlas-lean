/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.GroupTheory.Presentation
import Mathlib.Order.Filter.Finite

/-!
# Testing finite presentations by eventually multiplicative maps
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Filter Subgroup

universe u v w

variable {A : Type u} [Group A] {J : Type v} {Q : J → Type w} [∀ j, Group (Q j)]
    {L : Filter J} {f : ∀ j, A → Q j}

/- A family of maps which is eventually multiplicative at every pair of elements. -/
def EventuallyMul (L : Filter J) (f : ∀ j, A → Q j) : Prop :=
  ∀ a b, ∀ᶠ j in L, f j (a * b) = f j a * f j b

namespace EventuallyMul

/- Eventually multiplicative maps eventually send one to one. -/
theorem one (h : EventuallyMul L f) : ∀ᶠ j in L, f j 1 = 1 := by
  filter_upwards [h 1 1] with j hj
  rw [one_mul] at hj
  exact (mul_left_cancel (show f j 1 * f j 1 = f j 1 * 1 by rw [← hj, mul_one]))

/- Eventually multiplicative maps eventually preserve inverses. -/
theorem inv (h : EventuallyMul L f) (x : A) : ∀ᶠ j in L, f j x⁻¹ = (f j x)⁻¹ := by
  filter_upwards [h x⁻¹ x, h.one] with j hj h1
  rw [inv_mul_cancel, h1] at hj
  exact eq_inv_of_mul_eq_one_left hj.symm

/- For a finitely presented group, pointwise eventual multiplicativity implies pointwise
eventual agreement with genuine homomorphisms into the same target groups. -/
theorem lift (h : EventuallyMul L f) (hA : Group.IsFinitelyPresented A) :
    ∃ F : ∀ j, A →* Q j, ∀ a, ∀ᶠ j in L, F j a = f j a := by
  classical
  obtain ⟨n, π, hπ, R, hR, he⟩ := hA.out
  let w (j : J) : FreeGroup (Fin n) →* Q j := FreeGroup.lift fun i => f j (π (FreeGroup.of i))
  have hw (x : FreeGroup (Fin n)) : ∀ᶠ j in L, w j x = f j (π x) := by
    induction x using FreeGroup.induction_on with
    | one => simpa using h.one.mono (fun _ hh => hh.symm)
    | of i => exact Eventually.of_forall fun _ => FreeGroup.lift_apply_of
    | inv_of i hi =>
      filter_upwards [hi, h.inv (π (FreeGroup.of i))] with j hj hi'
      rw [map_inv, hj, map_inv, hi']
    | mul x y hx hy =>
      filter_upwards [hx, hy, h (π x) (π y)] with j hjx hjy hj
      rw [map_mul, hjx, hjy, map_mul, hj]
  have hker : ∀ᶠ j in L, π.ker ≤ (w j).ker := by
    filter_upwards [hR.eventually_all.mpr (fun r _ => hw r), h.one] with j hj hj'
    rw [← he]
    apply normalClosure_le_normal
    intro r hr
    have he' : π r = 1 := show r ∈ π.ker from he ▸ subset_normalClosure hr
    rw [SetLike.mem_coe, MonoidHom.mem_ker, hj _ hr, he', hj']
  let s := Function.surjInv hπ
  have hs : Function.RightInverse s π := Function.surjInv_eq hπ
  let F (j : J) : A →* Q j := if h' : π.ker ≤ (w j).ker then
    MonoidHom.liftOfRightInverse π s hs ⟨w j, h'⟩ else 1
  refine ⟨F, fun a => ?_⟩
  obtain ⟨x, rfl⟩ := hπ a
  filter_upwards [hker, hw x] with j hj heq
  rw [show F j = _ from dite_eq_left hj, MonoidHom.liftOfRightInverse_comp_apply]
  exact heq

end EventuallyMul

/- Conversely, among finitely generated groups, the lifting condition detects finite
presentability. -/
theorem finitelyPresented_of_eventual_lift (hA : Group.FG A)
    (h : ∀ {I : Type u} {B : I → Type u} [∀ i, Group (B i)] (L : Filter I)
      (f : ∀ i, A → B i), EventuallyMul L f →
        ∃ F : ∀ i, A →* B i, ∀ a, ∀ᶠ i in L, F i a = f i a) :
    Group.IsFinitelyPresented A := by
  classical
  obtain ⟨S, hS, π, hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp hA
  have : Finite S := hS.to_subtype
  let R (r : Finset (FreeGroup S)) := (r : Set (FreeGroup S)) ∩ (π.ker : Set (FreeGroup S))
  let K (r) := normalClosure (R r)
  let q (r) := QuotientGroup.mk' (K r)
  let s := Function.surjInv hπ
  have hs (a) : π (s a) = a := Function.surjInv_eq hπ a
  have hq (x y : FreeGroup S) (he : π x = π y) : ∀ᶠ r in atTop, q r x = q r y := by
    filter_upwards [eventually_ge_atTop ({x⁻¹ * y} : Finset (FreeGroup S))] with r hr
    apply QuotientGroup.eq.mpr
    apply subset_normalClosure
    refine ⟨hr (Finset.mem_singleton_self _), ?_⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  let f (r) (a : A) := q r (s a)
  have hf : EventuallyMul atTop f := by
    intro a b
    filter_upwards [hq (s (a * b)) (s a * s b) (by rw [map_mul, hs, hs, hs])] with r hr
    exact hr.trans (map_mul (q r) _ _)
  obtain ⟨F, hF⟩ := h _ f hf
  have he (x : FreeGroup S) : ∀ᶠ r in atTop, F r (π x) = q r x := by
    filter_upwards [hF (π x), hq (s (π x)) x (hs _)] with r h₁ h₂
    exact h₁.trans h₂
  obtain ⟨r, hr⟩ := (eventually_all.mpr (fun i : S => he (FreeGroup.of i))).exists
  have hcomp : (F r).comp π = q r := by
    apply FreeGroup.ext_hom
    exact hr
  have hker : π.ker = K r := by
    refine le_antisymm ?_ (normalClosure_le_normal fun _ hx => hx.2)
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    apply (QuotientGroup.eq_one_iff (N := K r) x).mp
    change q r x = 1
    rw [← hcomp, MonoidHom.comp_apply, hx, map_one]
  exact (Group.Presentation.ofFreeGroupHom π hπ (R r) hker).isFinitelyPresented
    (r.finite_toSet.inter_of_left _)

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
