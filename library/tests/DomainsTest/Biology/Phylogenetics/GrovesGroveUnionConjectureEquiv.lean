/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.GrovesGroveUnionConjectureEquiv

/-!
# Tests for the equivalence of the three forms of the grove union conjecture

For the database `{{1,2},{1,3},{1}}` of natural-number taxa, union closure and disjointness of
maximal groves are refuted directly. The equivalence then transfers each failure to the other
forms.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (Conjecture 1.1 and Lemma 3.8)][fischer2011groves] (not read; unverified).
-/

namespace DomainsTest.Biology.Phylogenetics.GrovesGroveUnionConjectureEquiv

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Domains.Biology.Phylogenetics.Groves

private def database : Finset (Finset ℕ) := {{1, 2}, {1, 3}, {1}}

private def left : Finset (Finset ℕ) := {{1, 2}, {1}}

private def right : Finset (Finset ℕ) := {{1, 3}, {1}}

/-- For `z ∈ {1, 2, 3}`, the binary tree on `{1, 2, 3}` with outgroup `z`. -/
private def tree (z : ℕ) : Finset (Finset ℕ) :=
  insert (({1, 2, 3} : Finset ℕ).erase z) {{1}, {2}, {3}, {1, 2, 3}}

-- Every cluster family containing the leaves and the root has the same restrictions to the members.
private theorem restriction_eq {H : Finset (Finset ℕ)}
    (hH : ({{1}, {2}, {3}, {1, 2, 3}} : Finset (Finset ℕ)) ⊆ H) {X : Finset ℕ}
    (hX : X ∈ database) : (H.image (· ∩ X)).erase ∅ = X.powerset.erase ∅ := by
  apply Subset.antisymm
  · refine erase_subset_erase _ fun T hT => ?_
    obtain ⟨C, -, rfl⟩ := mem_image.mp hT
    exact mem_powerset.mpr inter_subset_right
  · have h : ∀ X ∈ database, X.powerset.erase ∅ =
        (({{1}, {2}, {3}, {1, 2, 3}} : Finset (Finset ℕ)).image (· ∩ X)).erase ∅ := by decide
    rw [h X hX]
    exact erase_subset_erase _ (image_subset_image hH)

-- A resolved triplet `xy|z` would have to be displayed by the tree with outgroup `x`.
private theorem not_isGrove_database : ¬ IsGrove database := by
  intro h
  have hcross : IsCrossTriple (⊥ : Finpartition database) {1, 2, 3} := by
    refine isCrossTriple_iff.mpr ⟨by decide, by decide, fun B hB => ?_⟩
    obtain ⟨X, hX, rfl⟩ := Finpartition.mem_bot_iff.mp hB
    rw [singleton_biUnion]
    revert X
    decide
  obtain ⟨P, hP⟩ := groveCondition_iff.mp (isGrove_iff.mp h ⊥) ⟨_, hcross⟩
  obtain ⟨⟨x, y, z⟩, ht, hall⟩ := isInformativeFor_iff.mp hP
  obtain ⟨hcard, hsub, -⟩ := isCrossTriple_iff.mp ht
  have hU : database.biUnion id = {1, 2, 3} := by decide
  rw [hU] at hsub
  obtain ⟨K, hK⟩ := P.compatible
  obtain ⟨hK, hKP⟩ := isSupertree_iff.mp hK
  rw [hU] at hK
  have hleaves : ({{1}, {2}, {3}, {1, 2, 3}} : Finset (Finset ℕ)) ⊆ K := by
    have h₁ := hK.2.2.1 1 (by decide)
    have h₂ := hK.2.2.1 2 (by decide)
    have h₃ := hK.2.2.1 3 (by decide)
    simp [insert_subset_iff, h₁, h₂, h₃, hK.1]
  have hbinary : ∀ w ∈ ({1, 2, 3} : Finset ℕ), IsBinaryHierarchy {1, 2, 3} (tree w) := by
    unfold IsBinaryHierarchy
    decide
  have hnot : ∀ x ∈ ({1, 2, 3} : Finset ℕ), ∀ y ∈ ({1, 2, 3} : Finset ℕ),
      ∀ z ∈ ({1, 2, 3} : Finset ℕ), ({x, y, z} : Finset ℕ).card = 3 →
        ¬ ∃ C ∈ tree x, x ∈ C ∧ y ∈ C ∧ z ∉ C := by decide
  have hx : x ∈ ({1, 2, 3} : Finset ℕ) := hsub (by simp)
  refine hnot x hx y (hsub (by simp)) z (hsub (by simp)) hcard (hall (tree x) ?_)
  refine isSupertree_iff.mpr ⟨hU ▸ hbinary x hx, fun X => ?_⟩
  rw [← hKP X, restriction_eq hleaves X.property]
  exact restriction_eq (subset_insert _ _) X.property

-- Both two-member families are groves: the larger member contains every taxon.
private theorem isGrove_of_max {S : Finset (Finset ℕ)} (hS : S.biUnion id ∈ S) : IsGrove S := by
  refine isGrove_iff.mpr fun π => groveCondition_iff.mpr fun ⟨T, hT⟩ => ?_
  obtain ⟨-, hsub, hcross⟩ := isCrossTriple_iff.mp hT
  obtain ⟨B, hB, hSB⟩ := π.exists_mem hS
  exact (hcross B hB (hsub.trans (subset_biUnion_of_mem id hSB))).elim

private theorem isMaximalGrove_left : IsMaximalGrove IsGrove database left := by
  have h : ∀ X ∈ database, X ∉ left → insert X left = database := by decide
  exact isMaximalGrove_iff.mpr ⟨by decide, isGrove_of_max (by decide),
    fun X hX hXl => h X hX hXl ▸ not_isGrove_database⟩

private theorem isMaximalGrove_right : IsMaximalGrove IsGrove database right := by
  have h : ∀ X ∈ database, X ∉ right → insert X right = database := by decide
  exact isMaximalGrove_iff.mpr ⟨by decide, isGrove_of_max (by decide),
    fun X hX hXr => h X hX hXr ▸ not_isGrove_database⟩

-- `{{1,2},{1}}` and `{{1,3},{1}}` are groves sharing `{1}` whose union is not a grove.
private theorem not_unionClosed :
    ¬ ∀ (α : Type) [DecidableEq α], GroveUnionClosed (IsGrove (α := α)) := fun h =>
  not_isGrove_database (groveUnionClosed_iff.mp (h ℕ) left right
    (isGrove_of_max (by decide)) (isGrove_of_max (by decide)) (by decide))

-- They are also distinct maximal groves of the database that are not disjoint.
private theorem not_disjoint :
    ¬ ∀ (α : Type) [DecidableEq α], MaximalGrovesDisjoint (IsGrove (α := α)) := fun h =>
  absurd (maximalGrovesDisjoint_iff.mp (h ℕ) _ _ _ isMaximalGrove_left isMaximalGrove_right
    (by decide)) (by decide)

-- The failure of union closure passes to the partition form (first equivalence, forwards).
private theorem not_partition :
    ¬ ∀ (α : Type) [DecidableEq α], MaximalGrovesPartition (IsGrove (α := α)) := fun h =>
  not_unionClosed (groveUnionConjecture_equiv.1.mp h)

-- The failure of the partition form passes back to union closure (first equivalence, backwards).
example : ¬ ∀ (α : Type) [DecidableEq α], GroveUnionClosed (IsGrove (α := α)) := fun h =>
  not_partition (groveUnionConjecture_equiv.1.mpr h)

-- The overlapping maximal groves refute union closure (second equivalence, forwards).
example : ¬ ∀ (α : Type) [DecidableEq α], GroveUnionClosed (IsGrove (α := α)) := fun h =>
  not_disjoint (groveUnionConjecture_equiv.2.mp h)

-- The failure of union closure yields a database with two distinct maximal groves that share a
-- taxon set (second equivalence, backwards).
example : ∃ (α : Type) (_ : DecidableEq α) (D A B : Finset (Finset α)),
    IsMaximalGrove IsGrove D A ∧ IsMaximalGrove IsGrove D B ∧ A ≠ B ∧ ¬ Disjoint A B := by
  by_contra! h
  exact not_unionClosed (groveUnionConjecture_equiv.2.mpr fun α _ =>
    maximalGrovesDisjoint_iff.mpr fun D A B hA hB hAB => h α _ D A B hA hB hAB)

universe u

-- The partition and disjointness forms are equivalent in every universe.
example :
    (∀ (α : Type u) [DecidableEq α], MaximalGrovesPartition (IsGrove (α := α))) ↔
      ∀ (α : Type u) [DecidableEq α], MaximalGrovesDisjoint (IsGrove (α := α)) :=
  groveUnionConjecture_equiv.1.trans groveUnionConjecture_equiv.2

end DomainsTest.Biology.Phylogenetics.GrovesGroveUnionConjectureEquiv
