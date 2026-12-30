/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.Groves

/-!
# The three forms of the grove union conjecture are equivalent

The grove union conjecture has three forms, each quantified over all taxon types: nonempty maximal
groves partition every finite database, groves sharing a taxon set have a grove as their union,
and distinct maximal groves in any one database are disjoint. The proof refutes each form, so
they are equivalent because all three fail.

One database on three taxa refutes them all. In `{{0,1},{1,2},{1}}` every member has at most two
taxa, so all binary hierarchies on the three taxa have the same restrictions to the members, and
no assignment resolves the cross triple `{0,1,2}` of the partition into singletons. The database is
therefore not a grove, while its subfamilies `{{0,1},{1}}` and `{{1,2},{1}}` are groves since
neither has a cross triple. These two subfamilies are distinct maximal groves sharing `{1}`.

## Main results

* `Domains.Biology.Phylogenetics.Groves.groveUnionConjecture_equiv`: the three forms of the grove
  union conjecture are equivalent.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (§§3.1–3.2, 3.4–3.5)][fischer2011groves] (not read; unverified).
-/

namespace Domains.Biology.Phylogenetics.Groves

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

variable {α : Type*} [DecidableEq α]

/-- A binary hierarchy restricted to a set `X` of at most two of its taxa has every nonempty
subset of `X` as a cluster. -/
private theorem restriction_eq_of_card_le_two {S X : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (hXS : X ⊆ S) (hX : X.card ≤ 2) :
    (H.image (· ∩ X)).erase ∅ = X.powerset.erase ∅ := by
  ext T
  simp only [mem_erase, mem_image, mem_powerset, and_congr_right_iff]
  intro hT
  constructor
  · rintro ⟨C, -, rfl⟩
    exact inter_subset_right
  · intro hTX
    by_cases hTX' : T = X
    · exact ⟨S, hH.1, by rw [hTX', inter_eq_right.mpr hXS]⟩
    · have hlt : T.card < X.card := card_lt_card (hTX.ssubset_of_ne hTX')
      have hpos : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hT)
      obtain ⟨x, rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
      exact ⟨{x}, hH.2.2.1 x (hXS (singleton_subset_iff.mp hTX)), inter_eq_left.mpr hTX⟩

/-- If every member of a family has at most two taxa, no assignment is informative for any
partition: a triplet `xy|z` is avoided by a supertree with the cluster `{y,z}`. -/
private theorem not_isInformativeFor_of_card_le_two {S : Finset (Finset α)}
    (hS : ∀ X ∈ S, X.card ≤ 2) (π : Finpartition S) (P : TopologyAssignment S) :
    ¬ IsInformativeFor π P := by
  intro h
  obtain ⟨⟨x, y, z⟩, hT, hall⟩ := isInformativeFor_iff.mp h
  obtain ⟨hcard, hsub, -⟩ := isCrossTriple_iff.mp hT
  dsimp only at hcard hsub
  have hxy : x ≠ y := by
    rintro rfl
    rw [insert_idem] at hcard
    exact absurd (card_le_two (a := x) (b := z)) (by omega)
  have hxz : x ≠ z := by
    rintro rfl
    rw [insert_comm, pair_eq_singleton] at hcard
    exact absurd (card_le_two (a := y) (b := x)) (by omega)
  have hyz : ({y, z} : Finset α) ⊆ S.biUnion id := (subset_insert x _).trans hsub
  obtain ⟨H, hH, hHF⟩ := exists_isBinaryHierarchy_superset
    (S := S.biUnion id) (F := {{y, z}}) ⟨y, hyz (mem_insert_self y _)⟩
    (by simpa using hyz) (by simp)
  obtain ⟨K, hK⟩ := P.compatible
  obtain ⟨hK, hKP⟩ := isSupertree_iff.mp hK
  have hHP : IsSupertree P.trees H := isSupertree_iff.mpr ⟨hH, fun X => by
    have hXS : X.val ⊆ S.biUnion id := subset_biUnion_of_mem id X.property
    rw [← hKP X, restriction_eq_of_card_le_two hH hXS (hS X X.property),
      restriction_eq_of_card_le_two hK hXS (hS X X.property)]⟩
  obtain ⟨C, hC, hxC, hyC, hzC⟩ := hall H hHP
  rcases hH.2.2.2.1 C hC {y, z} (hHF (mem_singleton_self _)) with hle | hle | hdisj
  · simpa [hxy, hxz] using hle hxC
  · exact hzC (hle (by simp))
  · exact disjoint_left.mp hdisj hyC (by simp)

/-- A family having the union of its members as a member is a grove, since no partition of it
has a cross triple. -/
private theorem isGrove_of_biUnion_mem {S : Finset (Finset α)} (hS : S.biUnion id ∈ S) :
    IsGrove S := by
  refine isGrove_iff.mpr fun π => groveCondition_iff.mpr ?_
  rintro ⟨T, hT⟩
  obtain ⟨-, hsub, hcross⟩ := isCrossTriple_iff.mp hT
  obtain ⟨B, hB, hSB⟩ := π.exists_mem hS
  exact absurd (hsub.trans (subset_biUnion_of_mem id hSB)) (hcross B hB)

universe u

/-- The database `{{0,1},{1,2},{1}}` on three taxa is not a grove: `{0,1,2}` is a cross triple of
its partition into singletons, and no assignment is informative. -/
private theorem not_isGrove_threeTaxa :
    ¬ IsGrove ({{⟨0⟩, ⟨1⟩}, {⟨1⟩, ⟨2⟩}, {⟨1⟩}} : Finset (Finset (ULift.{u} (Fin 3)))) := by
  intro h
  obtain ⟨P, hP⟩ := groveCondition_iff.mp (isGrove_iff.mp h ⊥)
    ⟨{⟨0⟩, ⟨1⟩, ⟨2⟩}, isCrossTriple_iff.mpr ⟨by decide, by decide, fun B hB => by
      obtain ⟨X, hX, rfl⟩ := Finpartition.mem_bot_iff.mp hB
      rw [singleton_biUnion]
      revert X
      decide⟩⟩
  exact not_isInformativeFor_of_card_le_two (by decide) _ P hP

/-- The two groves `{{0,1},{1}}` and `{{1,2},{1}}` are maximal in `{{0,1},{1,2},{1}}`. -/
private theorem isMaximalGrove_threeTaxa :
    let D : Finset (Finset (ULift.{u} (Fin 3))) := {{⟨0⟩, ⟨1⟩}, {⟨1⟩, ⟨2⟩}, {⟨1⟩}}
    IsMaximalGrove IsGrove D {{⟨0⟩, ⟨1⟩}, {⟨1⟩}} ∧
      IsMaximalGrove IsGrove D {{⟨1⟩, ⟨2⟩}, {⟨1⟩}} := by
  intro D
  have hA : ∀ X ∈ D, X ∉ ({{⟨0⟩, ⟨1⟩}, {⟨1⟩}} : Finset (Finset (ULift.{u} (Fin 3)))) →
      insert X {{⟨0⟩, ⟨1⟩}, {⟨1⟩}} = D := by decide
  have hB : ∀ X ∈ D, X ∉ ({{⟨1⟩, ⟨2⟩}, {⟨1⟩}} : Finset (Finset (ULift.{u} (Fin 3)))) →
      insert X {{⟨1⟩, ⟨2⟩}, {⟨1⟩}} = D := by decide
  exact ⟨isMaximalGrove_iff.mpr ⟨by decide, isGrove_of_biUnion_mem (by decide),
      fun X hX hXA => by rw [hA X hX hXA]; exact not_isGrove_threeTaxa⟩,
    isMaximalGrove_iff.mpr ⟨by decide, isGrove_of_biUnion_mem (by decide),
      fun X hX hXB => by rw [hB X hX hXB]; exact not_isGrove_threeTaxa⟩⟩

/-- The following assertions, each quantified over all taxon types, are equivalent: nonempty
maximal groves partition every finite database; groves sharing a taxon set have a grove as their
union; and distinct maximal groves in any one database are disjoint. Maximality tests the addition
of a single taxon set from the database.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Conjecture 1.1 and Lemma 3.8)][fischer2011groves] (not read; unverified). -/
public theorem groveUnionConjecture_equiv :
    let partition := ∀ (α : Type u) [DecidableEq α], MaximalGrovesPartition (IsGrove (α := α))
    let unionClosed := ∀ (α : Type u) [DecidableEq α], GroveUnionClosed (IsGrove (α := α))
    let disjoint := ∀ (α : Type u) [DecidableEq α], MaximalGrovesDisjoint (IsGrove (α := α))
    (partition ↔ unionClosed) ∧ (unionClosed ↔ disjoint) := by
  intro partition unionClosed disjoint
  obtain ⟨hA, hB⟩ := isMaximalGrove_threeTaxa.{u}
  have hpartition : ¬ partition := by
    intro h
    obtain ⟨π, hπ⟩ := maximalGrovesPartition_iff.mp (h (ULift.{u} (Fin 3)))
      {{⟨0⟩, ⟨1⟩}, {⟨1⟩, ⟨2⟩}, {⟨1⟩}}
    exact absurd (π.eq_of_mem_parts ((hπ _).mpr ⟨by decide, hA⟩) ((hπ _).mpr ⟨by decide, hB⟩)
      (a := {⟨1⟩}) (by decide) (by decide)) (by decide)
  have hunion : ¬ unionClosed := fun h =>
    not_isGrove_threeTaxa.{u} (groveUnionClosed_iff.mp (h (ULift.{u} (Fin 3)))
      {{⟨0⟩, ⟨1⟩}, {⟨1⟩}} {{⟨1⟩, ⟨2⟩}, {⟨1⟩}} (isMaximalGrove_iff.mp hA).2.1
      (isMaximalGrove_iff.mp hB).2.1 (by decide))
  have hdisjoint : ¬ disjoint := fun h =>
    absurd (maximalGrovesDisjoint_iff.mp (h (ULift.{u} (Fin 3))) _ _ _ hA hB (by decide))
      (by decide)
  exact ⟨iff_of_false hpartition hunion, iff_of_false hunion hdisjoint⟩

end Domains.Biology.Phylogenetics.Groves
