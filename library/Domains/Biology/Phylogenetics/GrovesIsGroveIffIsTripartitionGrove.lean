/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.Groves

/-!
# Partitions into two or three blocks suffice to test for a grove

A cross triple `{a, b, c}` of a partition stays a cross triple after merging the blocks into
three classes: the blocks whose taxa miss `c`, those whose taxa include `c` but miss `b`, and
those whose taxa include both `b` and `c`, which must then miss `a`. At most three classes are
nonempty, and at least two are, since the whole family covers the triple. An assignment
informative for the merged partition is informative for the original one, because every cross
triple of the merged partition is a cross triple of the original partition.

## Main results

* `Domains.Biology.Phylogenetics.Groves.isGrove_iff_isTripartitionGrove`: a finite family of
  taxon sets is a grove if and only if it satisfies the grove condition for every partition into
  two or three blocks.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (§§3.1–3.2, 3.4–3.5)][fischer2011groves] (not read; unverified).
-/

namespace Domains.Biology.Phylogenetics.Groves

variable {α : Type*} [DecidableEq α]

/-- A cross triple of a partition is a cross triple of every refinement of it. -/
private lemma isCrossTriple_of_le {S : Finset (Finset α)} {π ρ : Finpartition S} (h : π ≤ ρ)
    {T : Finset α} (hT : IsCrossTriple ρ T) : IsCrossTriple π T := by
  obtain ⟨hcard, hsub, hcross⟩ := isCrossTriple_iff.mp hT
  refine isCrossTriple_iff.mpr ⟨hcard, hsub, fun B hB hTB => ?_⟩
  obtain ⟨C, hC, hBC⟩ := h hB
  exact hcross C hC (hTB.trans (Finset.biUnion_subset_biUnion_of_subset_left id hBC))

/-- The class of a block `B` when blocks are merged according to the taxa `b` and `c`: class `0`
if the taxa of `B` miss `c`, class `1` if they include `c` but miss `b`, and class `2` if they
include both. -/
private def blockClass (b c : α) (B : Finset (Finset α)) : Fin 3 :=
  if c ∈ B.biUnion id then if b ∈ B.biUnion id then 2 else 1 else 0

/-- Every partition with a cross triple `T` can be coarsened to a partition into two or three
blocks for which `T` is still a cross triple. -/
private lemma exists_coarsening {S : Finset (Finset α)} {π : Finpartition S} {T : Finset α}
    (hT : IsCrossTriple π T) :
    ∃ ρ : Finpartition S, π ≤ ρ ∧ (ρ.parts.card = 2 ∨ ρ.parts.card = 3) ∧ IsCrossTriple ρ T := by
  obtain ⟨hcard, hsub, hcross⟩ := isCrossTriple_iff.mp hT
  obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.mp hcard
  let f : Finset α → Fin 3 := fun X => blockClass b c (π.part X)
  let _ : DecidableRel (Setoid.ker f) := fun X Y => inferInstanceAs (Decidable (f X = f Y))
  let ρ : Finpartition S := Finpartition.ofSetSetoid (Setoid.ker f) S
  have hρ : ρ.parts = S.image fun X => {Y ∈ S | f X = f Y} := rfl
  have hle : π ≤ ρ := by
    intro B hB
    obtain ⟨X, hX⟩ := π.nonempty_of_mem_parts hB
    refine ⟨{Y ∈ S | f X = f Y}, hρ ▸ Finset.mem_image_of_mem _ (π.subset hB hX), fun Y hY => ?_⟩
    refine Finset.mem_filter.mpr ⟨π.subset hB hY, ?_⟩
    simp only [f, π.part_eq_of_mem hB hX, π.part_eq_of_mem hB hY]
  have hmem : ∀ Y ∈ S, ∀ x ∈ Y, x ∈ (π.part Y).biUnion id := fun Y hY x hx =>
    Finset.mem_biUnion.mpr ⟨Y, π.mem_part_self.mpr hY, hx⟩
  have hcross' : ∀ C ∈ ρ.parts, ¬ {a, b, c} ⊆ C.biUnion id := by
    intro C hC hTC
    rw [hρ] at hC
    obtain ⟨X, -, rfl⟩ := Finset.mem_image.mp hC
    have hex : ∀ x ∈ ({a, b, c} : Finset α), ∃ Y ∈ S, f X = f Y ∧ x ∈ Y := by
      intro x hx
      obtain ⟨Y, hY, hxY⟩ := Finset.mem_biUnion.mp (hTC hx)
      exact ⟨Y, (Finset.mem_filter.mp hY).1, (Finset.mem_filter.mp hY).2, hxY⟩
    obtain ⟨Ya, hYa, hfa, ha⟩ := hex a (by simp)
    obtain ⟨Yb, hYb, hfb, hb⟩ := hex b (by simp)
    obtain ⟨Yc, hYc, hfc, hc⟩ := hex c (by simp)
    -- The member containing `c` rules out class `0`, and the member containing `b` class `1`.
    have h0 : f X ≠ 0 := by
      rw [hfc]
      simp only [f, blockClass, hmem Yc hYc c hc, ite_true]
      split_ifs <;> decide
    have h1 : f X ≠ 1 := by
      rw [hfb]
      simp only [f, blockClass, hmem Yb hYb b hb, ite_true]
      split_ifs <;> decide
    rw [hfa] at h0 h1
    -- So the taxa of the block of the member containing `a` include the whole triple.
    have hcYa : c ∈ (π.part Ya).biUnion id := by
      by_contra h
      exact h0 (ite_eq_right h)
    have hbYa : b ∈ (π.part Ya).biUnion id := by
      by_contra h
      exact h1 ((ite_eq_left hcYa).trans (ite_eq_right h))
    apply hcross (π.part Ya) (π.part_mem.mpr hYa)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hmem Ya hYa a ha, hbYa, hcYa⟩
  refine ⟨ρ, hle, ?_, isCrossTriple_iff.mpr ⟨hcard, hsub, hcross'⟩⟩
  have hle3 : ρ.parts.card ≤ 3 := by
    have himg : ρ.parts = (S.image f).image fun i => {Y ∈ S | i = f Y} := by
      rw [hρ, Finset.image_image]
      rfl
    rw [himg]
    exact Finset.card_image_le.trans (by simpa using Finset.card_le_univ (S.image f))
  have hge2 : 1 < ρ.parts.card := by
    by_contra hcon
    obtain ⟨X, hX, -⟩ := Finset.mem_biUnion.mp (hsub (Finset.mem_insert_self a {b, c}))
    obtain ⟨C, hC, -⟩ := ρ.exists_mem hX
    refine hcross' C hC (hsub.trans (Finset.biUnion_subset_biUnion_of_subset_left id ?_))
    intro Y hY
    obtain ⟨D, hD, hYD⟩ := ρ.exists_mem hY
    rwa [Finset.card_le_one.mp (not_lt.mp hcon) C hC D hD]
  omega

/-- A finite family of taxon sets is a grove if and only if it passes the grove condition
for every split and every partition into three blocks. Each test asks for a compatible
assignment resolving some cross triple if there are any cross triples for that partition.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Theorem 3.7)][fischer2011groves] (not read; unverified). -/
public theorem isGrove_iff_isTripartitionGrove (S : Finset (Finset α)) :
    IsGrove S ↔ IsTripartitionGrove S := by
  refine ⟨fun h => isTripartitionGrove_iff.mpr fun π _ => isGrove_iff.mp h π, fun h => ?_⟩
  refine isGrove_iff.mpr fun π => groveCondition_iff.mpr ?_
  rintro ⟨T, hT⟩
  obtain ⟨ρ, hle, hcard, hTρ⟩ := exists_coarsening hT
  obtain ⟨P, hP⟩ := groveCondition_iff.mp (isTripartitionGrove_iff.mp h ρ hcard) ⟨T, hTρ⟩
  obtain ⟨t, ht, hdisp⟩ := isInformativeFor_iff.mp hP
  exact ⟨P, isInformativeFor_iff.mpr ⟨t, isCrossTriple_of_le hle ht, hdisp⟩⟩

end Domains.Biology.Phylogenetics.Groves
