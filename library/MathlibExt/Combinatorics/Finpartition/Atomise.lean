/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Original formalization by Tsutomu Okano (@toskua) with Meta Muse;
ported with permission.
-/

module

public import Mathlib.Order.Partition.Finpartition

@[expose] public section

open Finset

variable {α : Type*} [DecidableEq α]

namespace Finpartition

/-- For `v ∈ F`, the `atomise` filter for `{v}` keeps exactly the elements of `s` that lie in
`v` and in no other member of `F`. -/
private theorem filter_atomise_singleton_eq_filter {s : Finset α} {F : Finset (Finset α)}
    {v : Finset α} (hv : v ∈ F) :
    (s.filter fun i => ∀ u ∈ F, u ∈ ({v} : Finset (Finset α)) ↔ i ∈ u) =
      s.filter fun i => i ∈ v ∧ ∀ u ∈ F, u ≠ v → i ∉ u := by
  refine filter_congr fun i _ => ⟨fun h => ?_, fun ⟨hiv, h⟩ u hu => ?_⟩
  · refine ⟨(h v hv).mp (mem_singleton_self v), fun u hu huv hiu => huv ?_⟩
    exact mem_singleton.mp ((h u hu).mpr hiu)
  · rw [mem_singleton]
    by_cases huv : u = v
    · subst huv
      simp [hiv]
    · simp [huv, h u hu huv]

private theorem filter_atomise_singleton_eq {s B : Finset α}
    (hB : B ⊆ s) :
    (s.filter fun i =>
      ∀ u ∈ ({B} : Finset (Finset α)),
        u ∈ ({B} : Finset (Finset α)) ↔ i ∈ u) = B := by
  rw [filter_atomise_singleton_eq_filter (mem_singleton_self B)]
  simp [filter_mem_eq_inter, inter_eq_right.mpr hB]

/-- The `atomise` filter for the empty subfamily of `F` is `s` minus the union of `F`. -/
private theorem filter_atomise_empty_eq_sdiff_biUnion (s : Finset α) (F : Finset (Finset α)) :
    (s.filter fun i => ∀ u ∈ F, u ∈ (∅ : Finset (Finset α)) ↔ i ∈ u) = s \ F.biUnion id := by
  ext i
  simp [mem_filter, mem_sdiff, mem_biUnion]

private theorem filter_atomise_empty_eq {s B : Finset α} :
    (s.filter fun i =>
      ∀ u ∈ ({B} : Finset (Finset α)),
        u ∈ (∅ : Finset (Finset α)) ↔ i ∈ u) = s \ B := by
  rw [filter_atomise_empty_eq_sdiff_biUnion, singleton_biUnion, id]

theorem atomise_singleton_parts {s B : Finset α} (hB : B ⊆ s)
    (hBne : B.Nonempty) (hcompl : (s \ B).Nonempty) :
    (atomise s ({B} : Finset (Finset α))).parts = {B, s \ B} := by
  ext t
  rw [mem_atomise, mem_insert, mem_singleton]
  constructor
  · rintro ⟨-, Q, hQ, rfl⟩
    obtain rfl | rfl := subset_singleton_iff.mp hQ
    · exact .inr filter_atomise_empty_eq
    · exact .inl (filter_atomise_singleton_eq hB)
  · rintro (rfl | rfl)
    · exact ⟨hBne, {t}, Subset.rfl, filter_atomise_singleton_eq hB⟩
    · exact ⟨hcompl, ∅, empty_subset _, filter_atomise_empty_eq⟩

private theorem filter_atomise_compl_empty_eq {s B : Finset α} (hB : B ⊆ s) :
    (s.filter fun i =>
      ∀ u ∈ ((s \ B).map
        (⟨singleton, singleton_injective⟩ : α ↪ Finset α)),
        u ∈ (∅ : Finset (Finset α)) ↔ i ∈ u) = B := by
  rw [filter_atomise_empty_eq_sdiff_biUnion, map_eq_image, image_biUnion]
  change s \ (s \ B).biUnion singleton = B
  rw [biUnion_singleton_eq_self, Finset.sdiff_sdiff_eq_self hB]

private theorem filter_atomise_compl_singleton_eq {s B : Finset α} {x : α}
    (hx : x ∈ s \ B) :
    (s.filter fun i =>
      ∀ u ∈ ((s \ B).map
        (⟨singleton, singleton_injective⟩ : α ↪ Finset α)),
        u ∈ ({ {x} } : Finset (Finset α)) ↔ i ∈ u) = {x} := by
  rw [filter_atomise_singleton_eq_filter (v := {x}) (mem_map_of_mem _ hx)]
  ext y
  simp only [mem_filter, mem_singleton]
  refine ⟨fun h => h.2.1, fun hyx => ⟨hyx ▸ (mem_sdiff.mp hx).1, hyx, ?_⟩⟩
  intro u hu hux hyu
  obtain ⟨z, -, rfl⟩ := mem_map.mp hu
  exact hux (congrArg singleton ((mem_singleton.mp hyu).symm.trans hyx))

theorem atomise_compl_singletons_parts {s B : Finset α}
    (hB : B ⊆ s) (hBne : B.Nonempty) :
    (atomise s ((s \ B).map
      (⟨singleton, singleton_injective⟩ : α ↪ Finset α))).parts =
      insert B ((s \ B).map
        (⟨singleton, singleton_injective⟩ : α ↪ Finset α)) := by
  ext t
  rw [mem_atomise, mem_insert]
  constructor
  · rintro ⟨⟨i, hi⟩, Q, hQ, rfl⟩
    obtain rfl | ⟨u, hu⟩ := Q.eq_empty_or_nonempty
    · exact .inl (filter_atomise_compl_empty_eq hB)
    · have hQi : ∀ v ∈ Q, v = {i} := fun v hv => by
        have hiv := ((mem_filter.mp hi).2 v (hQ hv)).mp hv
        obtain ⟨y, -, rfl⟩ := mem_map.mp (hQ hv)
        exact congrArg singleton (mem_singleton.mp hiv).symm
      obtain rfl : Q = {u} :=
        eq_singleton_iff_unique_mem.mpr ⟨hu, fun v hv => (hQi v hv).trans (hQi u hu).symm⟩
      obtain ⟨x, hx, rfl⟩ := mem_map.mp (hQ hu)
      exact .inr (filter_atomise_compl_singleton_eq hx ▸ hQ hu)
  · rintro (rfl | ht)
    · exact ⟨hBne, ∅, empty_subset _, filter_atomise_compl_empty_eq hB⟩
    · obtain ⟨x, hx, rfl⟩ := mem_map.mp ht
      refine ⟨singleton_nonempty x, {{x}}, singleton_subset_iff.mpr ht, ?_⟩
      exact filter_atomise_compl_singleton_eq hx

end Finpartition
