/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SpectraSource.LinearAlgebra.Finsupp.ReducedFree

/-!
# Reduced free modules on a square of pointed sets

For injective pointed maps `j₁, j₂` into a common target with intersection `α`, the reduced free
modules form an exact sequence `0 → R[α] → R[β₁] ⊕ R[β₂] → R[ζ]`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open MathlibExt.SpectraSource ReducedFreeModule

variable (R : Type*) [Ring R]

section Retraction
variable {β ζ : Type*} (j : β → ζ) (hj : Function.Injective j) {b : β} {z : ζ} (hb : j b = z)

open Classical in
/- The retraction of the reduced free module onto the one of a pointed subset. -/
def retraction : ReducedFreeModule R z →ₗ[R] ReducedFreeModule R b :=
  lift R (fun t => if h : ∃ x, j x = t then mk R (a := b) h.choose else 0) (by
    have h : ∃ x, j x = z := ⟨b, hb⟩
    rw [dite_eq_left h, show h.choose = b from hj (h.choose_spec.trans hb.symm), mk_self])

lemma retraction_mk (x : β) : retraction R j hj hb (mk R (j x)) = mk R x := by
  have h : ∃ x', j x' = j x := ⟨x, rfl⟩
  rw [retraction, lift_mk, dite_eq_left h, show h.choose = x from hj h.choose_spec]

private lemma retraction_mk_of_not (t : ζ) (h : ¬ ∃ x, j x = t) :
    retraction R j hj hb (mk R t) = 0 := by
  rw [retraction, lift_mk, dite_eq_right h]

private lemma retraction_map (v : ReducedFreeModule R b) :
    retraction R j hj hb (map R j hb v) = v := by
  have h : retraction R j hj hb ∘ₗ map R j hb = LinearMap.id := by
    apply linearMap_ext
    intro x
    rw [LinearMap.comp_apply, map_mk, retraction_mk, LinearMap.id_apply]
  exact LinearMap.congr_fun h v

include hj in
/- An injective pointed map induces an injective map of reduced free modules. -/
theorem map_injective : Function.Injective (map R j hb) :=
  Function.LeftInverse.injective (retraction_map R j hj hb)

end Retraction

variable {α β₁ β₂ ζ : Type*} {i₁ : α → β₁} {i₂ : α → β₂} {j₁ : β₁ → ζ} {j₂ : β₂ → ζ}
  {a : α} {b₁ : β₁} {b₂ : β₂} {z : ζ}
  (ha₁ : i₁ a = b₁) (ha₂ : i₂ a = b₂) (hb₁ : j₁ b₁ = z) (hb₂ : j₂ b₂ = z)
  (hc : ∀ w, j₁ (i₁ w) = j₂ (i₂ w)) (hi₂ : Function.Injective i₂) (hj₁ : Function.Injective j₁)
  (hp : ∀ x y, j₁ x = j₂ y → ∃ w, i₁ w = x ∧ i₂ w = y)

include hc hp in
/- Restricting from the second set to the first goes through the intersection. -/
private lemma retraction_map_other (v : ReducedFreeModule R b₂) :
    retraction R j₁ hj₁ hb₁ (map R j₂ hb₂ v) = map R i₁ ha₁ (retraction R i₂ hi₂ ha₂ v) := by
  have h : retraction R j₁ hj₁ hb₁ ∘ₗ map R j₂ hb₂ =
      map R i₁ ha₁ ∘ₗ retraction R i₂ hi₂ ha₂ := by
    apply linearMap_ext
    intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, map_mk]
    by_cases hy : ∃ w, i₂ w = y
    · obtain ⟨w, rfl⟩ := hy
      rw [← hc, retraction_mk, retraction_mk, map_mk]
    · rw [retraction_mk_of_not R i₂ hi₂ ha₂ y hy, map_zero, retraction_mk_of_not]
      rintro ⟨x, hx⟩
      obtain ⟨w, _, hw⟩ := hp x y hx
      exact hy ⟨w, hw⟩
  exact LinearMap.congr_fun h v

include hj₁ hc hi₂ hp in
/- Two elements with opposite images in the union come from one element of the intersection. -/
theorem square_exact (hi₁ : Function.Injective i₁) (hj₂ : Function.Injective j₂)
    (u : ReducedFreeModule R b₁) (v : ReducedFreeModule R b₂)
    (h : map R j₁ hb₁ u + map R j₂ hb₂ v = 0) :
    ∃ w : ReducedFreeModule R a, map R i₁ ha₁ w = u ∧ map R i₂ ha₂ w = -v := by
  have h₁ := congrArg (retraction R j₁ hj₁ hb₁) h
  rw [map_add, retraction_map, retraction_map_other R ha₁ ha₂ hb₁ hb₂ hc hi₂ hj₁ hp, map_zero] at h₁
  have h₂ := congrArg (retraction R j₂ hj₂ hb₂) h
  rw [map_add, retraction_map, retraction_map_other R ha₂ ha₁ hb₂ hb₁ (fun w => (hc w).symm) hi₁ hj₂
    (fun y x e => (hp x y e.symm).imp fun _ => And.symm), map_zero] at h₂
  refine ⟨-retraction R i₂ hi₂ ha₂ v, ?_, ?_⟩
  · rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left h₁).symm
  · have hu : u = map R i₁ ha₁ (-retraction R i₂ hi₂ ha₂ v) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h₁
    rw [hu, retraction_map] at h₂
    exact eq_neg_of_add_eq_zero_left h₂

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
