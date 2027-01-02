/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.GrovesInformativeGroveUnionCounterexample

/-!
# Tests for the union of two informative groves

Consequences of `Domains.Biology.Phylogenetics.Groves.informativeGroveUnion_counterexample`: the
first family has a compatible assignment forcing a triplet on `{1,2,4}` or `{1,3,4}`, the union is
not strictly informative, and databases and families witness each of the three failures.
The partition, union and disjointness properties hold for the kind containing every family, so
their failure for informative groves is not automatic.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (Proposition 3.11 and its proof)][fischer2011groves] (not read; unverified).
-/

namespace DomainsTest.Biology.Phylogenetics.GrovesInformativeGroveUnionCounterexample

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.Groves
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

private def left : Finset (Finset ℕ) := {{1, 2, 3}, {2, 3, 4}, {4}}

private def right : Finset (Finset ℕ) := {{4, 5, 6}, {5, 6, 7}, {4}}

-- The two families have one common member and one common taxon.
example : left ∩ right = {{4}} ∧ left.biUnion id ∩ right.biUnion id = {4} := by decide

-- First conjunct: some assignment on the first family forces a triplet on a triple of its taxa
-- contained in no member, so on `{1,2,4}` or `{1,3,4}`.
example : ∃ P : TopologyAssignment left, ∃ t : Triplet ℕ,
    (({t.x, t.y, t.z} : Finset ℕ) = {1, 2, 4} ∨ ({t.x, t.y, t.z} : Finset ℕ) = {1, 3, 4}) ∧
      ∀ H, IsSupertree P.trees H → DisplaysTriplet H t := by
  obtain ⟨_, π, P, hP⟩ := isInformativeGrove_iff.mp informativeGroveUnion_counterexample.1
  obtain ⟨t, ht, hforced⟩ := isInformativeFor_iff.mp hP
  refine ⟨P, t, ?_, hforced⟩
  obtain ⟨hcard, hsub, hcross⟩ := isCrossTriple_iff.mp ht
  have hmem : ∀ X ∈ left, ¬ ({t.x, t.y, t.z} : Finset ℕ) ⊆ X := fun X hX hs => by
    obtain ⟨B, hB, hXB⟩ := π.exists_mem hX
    exact hcross B hB (hs.trans (subset_biUnion_of_mem id hXB))
  have hall : ∀ T ∈ (left.biUnion id).powerset, T.card = 3 → (∀ X ∈ left, ¬ T ⊆ X) →
      T = {1, 2, 4} ∨ T = {1, 3, 4} := by decide
  exact hall _ (mem_powerset.mpr hsub) hcard hmem

-- Second conjunct: the second family is a grove, so its partition separating `{5,6,7}` from the
-- other two members, which has the cross triple `{4,5,7}`, has an informative assignment.
example (π : Finpartition right) (hπ : π.parts = {{{4, 5, 6}, {4}}, {{5, 6, 7}}}) :
    ∃ P, IsInformativeFor π P := by
  have hG := (isInformativeGrove_iff.mp informativeGroveUnion_counterexample.2.1).1
  refine groveCondition_iff.mp (isGrove_iff.mp hG π) ⟨{4, 5, 7}, isCrossTriple_iff.mpr ?_⟩
  rw [hπ]
  decide

-- Third and fourth conjuncts: the union is not strictly informative either.
example : ¬ IsStrictlyInformativeGrove (left ∪ right) := by
  intro h
  obtain ⟨hG, hinf⟩ := isStrictlyInformativeGrove_iff.mp h
  exact informativeGroveUnion_counterexample.2.2.2.1
    (isInformativeGrove_iff.mpr ⟨hG, ⊥, hinf ⊥ (by decide)⟩)

-- Fifth conjunct: some finite database is not partitioned by its nonempty maximal informative
-- groves.
example : ∃ D : Finset (Finset ℕ), ∀ π : Finpartition D, ∃ S,
    ¬ (S ∈ π.parts ↔ S.Nonempty ∧ IsMaximalGrove IsInformativeGrove D S) := by
  have h := informativeGroveUnion_counterexample.2.2.2.2.1
  rw [maximalGrovesPartition_iff] at h
  push Not at h
  obtain ⟨D, hD⟩ := h
  refine ⟨D, fun π => ?_⟩
  obtain ⟨S, hS⟩ := hD π
  exact ⟨S, by tauto⟩

-- Sixth conjunct: two informative groves with a common member and no informative grove as
-- their union.
example : ∃ A B : Finset (Finset ℕ), IsInformativeGrove A ∧ IsInformativeGrove B ∧
    (A ∩ B).Nonempty ∧ ¬ IsInformativeGrove (A ∪ B) := by
  have h := informativeGroveUnion_counterexample.2.2.2.2.2.1
  rw [groveUnionClosed_iff] at h
  push Not at h
  exact h

-- Seventh conjunct: a taxon set may lie in two different maximal informative groves.
example : ∃ (D A B : Finset (Finset ℕ)) (X : Finset ℕ), A ≠ B ∧ X ∈ A ∧ X ∈ B ∧
    IsMaximalGrove IsInformativeGrove D A ∧ IsMaximalGrove IsInformativeGrove D B := by
  have h := informativeGroveUnion_counterexample.2.2.2.2.2.2
  rw [maximalGrovesDisjoint_iff] at h
  push Not at h
  obtain ⟨D, A, B, hA, hB, hne, hd⟩ := h
  obtain ⟨X, hXA, hXB⟩ := not_disjoint_iff.mp hd
  exact ⟨D, A, B, X, hne, hXA, hXB, hA, hB⟩

-- All three properties hold for the kind containing every family.
example : MaximalGrovesPartition (fun _ : Finset (Finset ℕ) => True) ∧
    GroveUnionClosed (fun _ : Finset (Finset ℕ) => True) ∧
    MaximalGrovesDisjoint (fun _ : Finset (Finset ℕ) => True) := by
  have hmax : ∀ D S : Finset (Finset ℕ), IsMaximalGrove (fun _ => True) D S ↔ S = D := by
    intro D S
    rw [isMaximalGrove_iff]
    refine ⟨fun h => h.1.antisymm fun X hX => by_contra fun hn => h.2.2 X hX hn trivial, ?_⟩
    rintro rfl
    exact ⟨le_rfl, trivial, fun X hX hn => absurd hX hn⟩
  refine ⟨maximalGrovesPartition_iff.mpr fun D => ?_,
    groveUnionClosed_iff.mpr fun _ _ _ _ _ => trivial,
    maximalGrovesDisjoint_iff.mpr fun D A B hA hB hne =>
      absurd (((hmax D A).mp hA).trans ((hmax D B).mp hB).symm) hne⟩
  rcases D.eq_empty_or_nonempty with rfl | hD
  · refine ⟨⊥, fun S => ?_⟩
    rw [hmax]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h.2 h.1.ne_empty⟩
  · refine ⟨Finpartition.indiscrete hD.ne_empty, fun S => ?_⟩
    rw [hmax, Finpartition.indiscrete_parts, mem_singleton]
    exact ⟨fun h => ⟨h ▸ hD, h⟩, fun h => h.2⟩

end DomainsTest.Biology.Phylogenetics.GrovesInformativeGroveUnionCounterexample
