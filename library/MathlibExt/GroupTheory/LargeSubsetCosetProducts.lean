/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Products of large subsets of a subgroup and a coset

If `A ⊆ a H` and `B ⊆ H b` for a finite subgroup `H` with `#A + #B > #H`, then
`a H b ⊆ A * B`: for `h ∈ H` the translates `a⁻¹ A` and `h (B b⁻¹)⁻¹` are subsets of `H` of total
size more than `#H`, so they meet. Applying this to the four products of `S₁⁻¹, S₂⁻¹` with
`S₁, S₂`, where `S₁ ⊆ H` and `S₂ ⊆ H v` each have more than `#H / 2` elements, identifies
`(S₁ ∪ S₂)⁻¹ * (S₁ ∪ S₂)` with `H ∪ H v ∪ v⁻¹ H ∪ v⁻¹ H v`.

## Main results

* `Subgroup.inv_mul_union_eq_of_card_lt_two_mul`: the product set identity.
-/

@[expose] public section

open Finset
open scoped Pointwise

private lemma mul_eq_of_card_lt {G : Type*} [Group G] (H : Subgroup G) [Fintype H] {a b : G}
    {A B : Finset G} (hA : (A : Set G) ⊆ {a} * (H : Set G))
    (hB : (B : Set G) ⊆ (H : Set G) * {b}) (hcard : Fintype.card H < #A + #B) :
    (A : Set G) * B = {a} * (H : Set G) * {b} := by
  classical
  simp only [Set.singleton_mul, Set.mul_singleton] at *
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨⟨h, hh, rfl⟩, k, hk, rfl⟩ := And.intro (hA hx) (hB hy)
    exact ⟨_, ⟨h * k, H.mul_mem hh hk, rfl⟩, by simp only [mul_assoc]⟩
  · rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    obtain ⟨p, hp⟩ := inter_nonempty_of_card_lt_card_add_card (s := (H : Set G).toFinset)
      (t := A.image (a⁻¹ * ·)) (u := B.image fun y => h * (y * b⁻¹)⁻¹)
      (image_subset_iff.mpr fun x hx => by simpa using hA hx)
      (image_subset_iff.mpr fun y hy => by
        simpa using H.mul_mem hh (H.inv_mem (by simpa using hB hy : y * b⁻¹ ∈ H)))
      (by rwa [Set.toFinset_card, card_image_of_injective _ (mul_right_injective _),
        card_image_of_injective _ fun x y h => by simpa using h])
    simp only [mem_inter, mem_image] at hp
    obtain ⟨⟨x, hx, rfl⟩, y, hy, he⟩ := hp
    exact ⟨x, hx, y, hy, by simp [← eq_inv_mul_iff_mul_eq.mp he, mul_assoc]⟩

/-- Let `H` be a finite subgroup, `S₁ ⊆ H` and `S₂ ⊆ H * {v}` with `#H < 2 * #S₁` and
`#H < 2 * #S₂`. Then `(S₁ ∪ S₂)⁻¹ * (S₁ ∪ S₂) = H ∪ H v ∪ v⁻¹ H ∪ v⁻¹ H v`. -/
theorem Subgroup.inv_mul_union_eq_of_card_lt_two_mul {G : Type*} [Group G]
    (H : Subgroup G) [Fintype H] (v : G) (S₁ S₂ : Finset G)
    (hS₁ : (S₁ : Set G) ⊆ H) (hS₂ : (S₂ : Set G) ⊆ (H : Set G) * {v})
    (hcard1 : Fintype.card H < 2 * #S₁) (hcard2 : Fintype.card H < 2 * #S₂) :
    ((S₁ : Set G) ∪ S₂)⁻¹ * ((S₁ : Set G) ∪ S₂) =
      (H : Set G) ∪ ((H : Set G) * {v}) ∪ ({v⁻¹} * (H : Set G)) ∪ ({v⁻¹} * (H : Set G) * {v}) := by
  classical
  have h1 : (S₁ : Set G) ⊆ (H : Set G) * {1} := by simpa using hS₁
  have h1' : ((S₁⁻¹ : Finset G) : Set G) ⊆ {1} * (H : Set G) := fun x hx => by
    simpa using H.inv_mem (hS₁ (by simpa using hx : x⁻¹ ∈ (S₁ : Set G)))
  have h2' : ((S₂⁻¹ : Finset G) : Set G) ⊆ {v⁻¹} * (H : Set G) := fun x hx => by
    simpa using H.inv_mem (by simpa using hS₂ (by simpa using hx) : x⁻¹ * v⁻¹ ∈ H)
  rw [Set.union_inv, Set.union_mul, Set.mul_union, Set.mul_union, ← Finset.coe_inv,
    ← Finset.coe_inv, mul_eq_of_card_lt H h1' h1, mul_eq_of_card_lt H h1' hS₂,
    mul_eq_of_card_lt H h2' h1, mul_eq_of_card_lt H h2' hS₂]
  · simp [Set.union_assoc]
  all_goals rw [card_inv]; omega
