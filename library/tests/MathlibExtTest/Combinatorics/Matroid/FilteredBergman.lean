/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.Matroid.Rank.ENat
import MathlibExt.Combinatorics.Matroid.FilteredBergman

/-! # Tests for order-filter cones and their flip centers -/

open Matroid Set MathlibExt.Combinatorics.Matroid

noncomputable section

namespace FilteredBergmanTest

private abbrev two := freeOn (univ : Set Bool)

private abbrev parallelPair := (freeOn (univ : Set Unit)).comap (fun _ : Bool => ())

private theorem proper_singleton : ({false} : Set Bool) ⊂ univ :=
  (ssubset_iff_of_subset (subset_univ _)).mpr ⟨true, mem_univ _, by simp⟩

/-- For the empty flag the intersection is the whole ground. The singleton is
strictly inside it, but the whole ground is not. -/
example : coneIndex two ∅ {false} ∅ ∧ ¬ coneIndex two ∅ univ ∅ := by
  rw [coneIndex_empty_iff, coneIndex_empty_iff, freeOn_ground, freeOn_closure_eq, inter_univ]
  exact ⟨⟨proper_singleton, (ssubset_iff_subset_ne.mp proper_singleton).2, by simp⟩,
    fun h => h.1.2 (Subset.refl _)⟩

/-- The two points in the parallel pair form a loopless matroid of rank one.
The same singleton is a strict subset, but its closure is the forbidden ground. -/
example : parallelPair.Loopless ∧ parallelPair.eRank = 1 ∧
    ({false} : Set Bool) ⊂ parallelPair.E ∧ ¬ coneIndex parallelPair ∅ {false} ∅ := by
  have he : parallelPair.E = univ := by simp [parallelPair]
  have hc : parallelPair.closure {false} = parallelPair.E := by
    simp [parallelPair, comap_closure_eq, freeOn_closure_eq]
  have hb : parallelPair.IsBase {false} := by
    refine isBase_iff_indep_closure_eq.mpr ⟨?_, hc⟩
    exact comap_indep_iff.mpr ⟨freeOn_indep (subset_univ _), subsingleton_singleton.injOn _⟩
  refine ⟨⟨?_⟩, by rw [← hb.encard_eq_eRank]; simp, he.symm ▸ proper_singleton, ?_⟩
  · rw [← parallelPair.closure_empty]
    simp [parallelPair, comap_closure_eq, freeOn_closure_eq]
  · exact fun h => (coneIndex_empty_iff.mp h).2.1 hc

/-- With no points and no flats the quotient origin is represented by all constants. -/
example (x : Bool → ℝ) : x ∈ filterCone ∅ ∅ ↔ x false = x true := by
  rw [filterCone_empty]
  constructor
  · rintro ⟨c, rfl⟩
    rfl
  · intro h
    exact ⟨x false, funext fun i => by cases i <;> first | rfl | exact h⟩

/-- Modulo constants, the first point vector generates a ray rather than a line. -/
example (x : Bool → ℝ) : x ∈ filterCone {false} ∅ ↔ x true ≤ x false := by
  constructor
  · rintro ⟨a, b, c, ha, _, he⟩
    rw [he true, he false]
    simpa using ha false (mem_singleton _)
  · intro hx
    refine ⟨fun _ => x false - x true, 0, x true, fun _ _ => sub_nonneg.mpr hx,
      by simp, ?_⟩
    intro i
    cases i <;> simp

/-- Adding the singleton is a valid flip on two free points. -/
private theorem flip : filterFlip two ∅ {{false}} {false} := by
  refine ⟨filterOfFlats.empty _, isFlat_iff_closure_eq.mpr (by simp [two]),
    singleton_nonempty _, (ssubset_iff_subset_ne.mp proper_singleton).2, by simp, ?_, by simp⟩
  intro Y _ hY hlt
  obtain ⟨b, hb, hne⟩ := (ssubset_iff_of_subset hlt.1).mp hlt
  exfalso
  apply hY
  rw [freeOn_ground]
  apply eq_univ_of_forall
  cases b
  · exact (hne (mem_singleton _)).elim
  · intro i
    cases i
    · exact hlt.1 (mem_singleton _)
    · exact hb

/-- The old singleton index disappears, but a flag containing the new center
now generates a legal target cone with no point generators. -/
example : ¬ coneIndex two {{false}} {false} ∅ ∧
    coneIndex two {{false}} ∅ {{false}} ∧ filterCone ∅ {{false}} ∈ filteredFan two {{false}} := by
  have hc : coneIndex two ∅ ∅ ∅ := by
    rw [coneIndex_empty_iff, freeOn_ground, freeOn_closure_eq, inter_univ]
    exact ⟨empty_ssubset.mpr univ_nonempty, univ_nonempty.ne_empty.symm, by simp⟩
  have hn : two.closure ∅ ≠ {false} := by simp [two]
  refine ⟨?_, ?_, ?_⟩
  · rw [flip.old_flag (by simp)]
    simp [two]
  · simpa only [insert_empty_eq] using (flip.new_flag (C := ∅) (by simp)).mpr
      ⟨hc, hn, empty_ssubset.mpr (singleton_nonempty _), by simp⟩
  · exact flip.mem_target_fan.mpr ⟨∅, ∅, hc, hn,
      Or.inr ⟨empty_ssubset.mpr (singleton_nonempty _), by simp, by simp⟩⟩

/-- Across the flip, a point and its singleton flat give two presentations of the
same cone: their generator classes coincide. -/
example : filterCone ({false} : Set Bool) ∅ = filterCone ∅ {{false}} := by
  rw [(filterCone_quotient _ _).1, (filterCone_quotient _ _).1]
  simp

/-- A singleton cannot be adjoined first on three free points: doing so would
skip the proper superflat `{0,1}`. -/
example (Q : Set (Set (Fin 3))) : ¬ filterFlip (freeOn univ) ∅ Q {0} := by
  rintro ⟨_, _, _, _, _, hmax, _⟩
  have hp : ({0, 1} : Set (Fin 3)) ≠ univ := by
    intro h
    have ht : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h.symm ▸ mem_univ _
    simp at ht
  have hs : ({0} : Set (Fin 3)) ⊂ {0, 1} := by
    refine ⟨by simp, fun h => ?_⟩
    have := h (show (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) by simp)
    simp at this
  exact hmax {0, 1} (isFlat_iff_closure_eq.mpr (by simp)) hp hs

end FilteredBergmanTest

end
