/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.Groves

/-!
# Strictly informative groves are not closed under union

Two strictly informative groves on the taxa `1, 2, 3, 4` share the taxon set `{1,2,3}`, but their
union is informative but not strictly informative. The families `{{1,2,3},{2,3,4}}`,
`{{1,2,3},{1,3,4}}` and
`{{1,2,3},{2,3,4},{1,3,4}}` are treated together. A binary hierarchy containing the clusters
`{1,2}` and `{1,2,3}` induces trees on their members, and every supertree of these trees displays
the rooted triplet `12|4`. This assignment is informative for each partition in which no block
covers `{1,2,4}`. In the union any two members already cover all four taxa, so a partition into
two blocks has no cross triple and no informative assignment.

## Main results

* `Domains.Biology.Phylogenetics.Groves.strictlyInformativeGroveUnion_counterexample`: the
  families `{{1,2,3},{2,3,4}}` and `{{1,2,3},{1,3,4}}` are strictly informative groves with a
  common member, and their union is a grove that is not strictly informative.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (§§3.1–3.2, 3.4–3.5)][fischer2011groves] (not read; unverified).
-/

namespace Domains.Biology.Phylogenetics.Groves

open Finset Cslib.Bioinformatics.Phylogenetics.Splits

/-- Let `S` be a family on the taxa `1, 2, 3, 4` containing `{1,2,3}` and a member `X` with
`3, 4 ∈ X` and `1 ∈ X` or `2 ∈ X`. For every partition `π` of `S` in which no block covers
`{1,2,4}`, there is an informative assignment for `π` (constructed from a binary hierarchy whose
supertrees display `12|4`). -/
private theorem exists_isInformativeFor {S : Finset (Finset ℕ)}
    (hU : S.biUnion id = {1, 2, 3, 4}) (hS : {1, 2, 3} ∈ S) {X : Finset ℕ} (hX : X ∈ S)
    (h₃ : 3 ∈ X) (h₄ : 4 ∈ X) (h₁₂ : 1 ∈ X ∨ 2 ∈ X) (π : Finpartition S)
    (hπ : ∀ B ∈ π.parts, ¬ {1, 2, 4} ⊆ B.biUnion id) : ∃ P, IsInformativeFor π P := by
  obtain ⟨H, hH, hsub⟩ := exists_isBinaryHierarchy_superset (S := S.biUnion id)
    (F := {{1, 2}, {1, 2, 3}}) (by rw [hU]; decide) (by rw [hU]; decide) (by decide)
  let P : S → Finset (Finset ℕ) := fun Y => (H.image (· ∩ Y.val)).erase ∅
  have hP : IsSupertree P H := isSupertree_iff.mpr ⟨hH, fun _ => rfl⟩
  refine ⟨⟨P, H, hP⟩, isInformativeFor_iff.mpr
    ⟨⟨1, 2, 4⟩, isCrossTriple_iff.mpr ⟨by decide, by rw [hU]; decide, hπ⟩, fun K hK => ?_⟩⟩
  rw [isSupertree_iff] at hK
  -- Every cluster of `H` meeting a member `Y` agrees on `Y` with a cluster of the supertree `K`.
  have key : ∀ Y ∈ S, ∀ C ∈ H, (C ∩ Y).Nonempty → ∃ D ∈ K, D ∩ Y = C ∩ Y := by
    intro Y hY C hC hne
    have h : C ∩ Y ∈ (K.image (· ∩ Y)).erase ∅ := by
      rw [hK.2 ⟨Y, hY⟩]
      exact mem_erase.mpr ⟨hne.ne_empty, mem_image_of_mem _ hC⟩
    exact mem_image.mp (mem_of_mem_erase h)
  obtain ⟨C, hC, hCe⟩ := key {1, 2, 3} hS {1, 2} (hsub (by decide)) (by decide)
  obtain ⟨D, hD, hDe⟩ := key X hX {1, 2, 3} (hsub (by decide))
    ⟨3, mem_inter.mpr ⟨by decide, h₃⟩⟩
  rw [Finset.ext_iff] at hCe hDe
  have hC₁ : 1 ∈ C := by simpa using hCe 1
  have hC₂ : 2 ∈ C := by simpa using hCe 2
  have hC₃ : 3 ∉ C := by simpa using hCe 3
  have hD₃ : 3 ∈ D := by simpa [h₃] using hDe 3
  have hD₄ : 4 ∉ D := by simpa [h₄] using hDe 4
  refine ⟨C, hC, hC₁, hC₂, fun hC₄ => ?_⟩
  rcases hK.1.2.2.2.1 C hC D hD with h | h | h
  · exact hD₄ (h hC₄)
  · exact hC₃ (h hD₃)
  · rcases h₁₂ with h₁ | h₂
    · exact disjoint_left.mp h hC₁ (by simpa [h₁] using hDe 1)
    · exact disjoint_left.mp h hC₂ (by simpa [h₂] using hDe 2)

/-- Let `S` be a family on the taxa `1, 2, 3, 4` containing `{1,2,3}` and a member `X` with
`3, 4 ∈ X` and `1 ∈ X` or `2 ∈ X`. If every subfamily covering `{1,2,4}` covers all taxa of `S`,
then `S` is a grove: a block covering `{1,2,4}` would leave no cross triple. -/
private theorem isGrove_of_covers {S : Finset (Finset ℕ)}
    (hU : S.biUnion id = {1, 2, 3, 4}) (hS : {1, 2, 3} ∈ S) {X : Finset ℕ} (hX : X ∈ S)
    (h₃ : 3 ∈ X) (h₄ : 4 ∈ X) (h₁₂ : 1 ∈ X ∨ 2 ∈ X)
    (hcov : ∀ B ∈ S.powerset, {1, 2, 4} ⊆ B.biUnion id → B.biUnion id = S.biUnion id) :
    IsGrove S := by
  refine isGrove_iff.mpr fun π => groveCondition_iff.mpr ?_
  rintro ⟨T, hT⟩
  obtain ⟨-, hTS, hTπ⟩ := isCrossTriple_iff.mp hT
  refine exists_isInformativeFor hU hS hX h₃ h₄ h₁₂ π fun B hB hB' => hTπ B hB ?_
  rwa [hcov B (mem_powerset.mpr (π.le hB)) hB']

/-- Let `S` be a family on the taxa `1, 2, 3, 4` containing `{1,2,3}` and a member `X` with
`3, 4 ∈ X` and `1 ∈ X` or `2 ∈ X`. If only `S` itself among its subfamilies covers `{1,2,4}`,
then `S` is a strictly informative grove: no block of a partition with at least two blocks is all
of `S`. -/
private theorem isStrictlyInformativeGrove_of_covers {S : Finset (Finset ℕ)}
    (hU : S.biUnion id = {1, 2, 3, 4}) (hS : {1, 2, 3} ∈ S) {X : Finset ℕ} (hX : X ∈ S)
    (h₃ : 3 ∈ X) (h₄ : 4 ∈ X) (h₁₂ : 1 ∈ X ∨ 2 ∈ X)
    (hcov : ∀ B ∈ S.powerset, {1, 2, 4} ⊆ B.biUnion id → B = S) :
    IsStrictlyInformativeGrove S := by
  refine isStrictlyInformativeGrove_iff.mpr ⟨isGrove_of_covers hU hS hX h₃ h₄ h₁₂
    fun B hB hB' => by rw [hcov B hB hB'], fun π hπ => ?_⟩
  refine exists_isInformativeFor hU hS hX h₃ h₄ h₁₂ π fun B hB hB' => ?_
  obtain ⟨C, hC, hCB⟩ := exists_mem_ne hπ B
  have hCS : C ≤ B := (π.le hC).trans (hcov B (mem_powerset.mpr (π.le hB)) hB').ge
  exact π.ne_bot hC ((π.disjoint hC hB hCB).eq_bot_of_le hCS)

/-- The families `{{1,2,3},{2,3,4}}` and `{{1,2,3},{1,3,4}}` are strictly informative groves
and share a taxon set. Their union is a grove but lacks an informative assignment for at least
one nontrivial partition.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Proposition 3.12 and its proof)][fischer2011groves] (not read; unverified). -/
public theorem strictlyInformativeGroveUnion_counterexample :
    let A : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}}
    let B : Finset (Finset ℕ) := {{1, 2, 3}, {1, 3, 4}}
    IsStrictlyInformativeGrove A ∧ IsStrictlyInformativeGrove B ∧ (A ∩ B).Nonempty ∧
      IsGrove (A ∪ B) ∧ ¬ IsStrictlyInformativeGrove (A ∪ B) := by
  intro A B
  refine ⟨isStrictlyInformativeGrove_of_covers (X := {2, 3, 4}) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    isStrictlyInformativeGrove_of_covers (X := {1, 3, 4}) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), by decide,
    isGrove_of_covers (X := {2, 3, 4}) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide), fun h => ?_⟩
  -- The first block `{{1,2,3},{2,3,4}}` covers all four taxa, so there is no cross triple.
  let π : Finpartition (A ∪ B) :=
    (Finpartition.indiscrete (a := A) (by decide)).extend (b := {{1, 3, 4}})
      (by decide) (by decide) (by decide)
  obtain ⟨P, hP⟩ := (isStrictlyInformativeGrove_iff.mp h).2 π
    (by rw [Finpartition.card_extend]; decide)
  obtain ⟨t, ht, -⟩ := isInformativeFor_iff.mp hP
  obtain ⟨-, htS, htπ⟩ := isCrossTriple_iff.mp ht
  have hA : A.biUnion id = (A ∪ B).biUnion id := by decide
  exact htπ A (by simp [π]) (hA ▸ htS)

end Domains.Biology.Phylogenetics.Groves
