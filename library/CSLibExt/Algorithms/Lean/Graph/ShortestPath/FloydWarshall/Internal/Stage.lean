/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Internal.Execution
import all CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Internal.Paths
import all CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Internal.Simplify

/-!
# Floyd-Warshall stage invariant

Internal realization and optimality facts for the mathematical stage recurrence.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloydWarshall.Internal

lemma stageValue_realized {n : Nat} (weight : Fin n → Fin n → WithTop Int)
    (k : Nat) (hk : k ≤ n) (source target : Fin n) (distance : Int)
    (hdistance : stageValue weight k hk source target = (distance : WithTop Int)) :
    ∃ path, IsWeightedPath weight source target path ∧
      InternalVerticesBelow k path ∧ pathWeight weight path = (distance : WithTop Int) := by
  induction k generalizing source target distance with
  | zero =>
      simp only [stageValue, initialValue] at hdistance
      rcases min_choice (weight source target) (if source = target then 0 else ⊤) with h | h <;>
        rw [h] at hdistance
      · exact ⟨[source, target], weightedPath_pair weight (by simp [hdistance]),
          by simp [InternalVerticesBelow], by simp [pathWeight, hdistance]⟩
      · split_ifs at hdistance with heq
        · subst heq
          exact ⟨[source], List.isChainFromTo_singleton, by simp [InternalVerticesBelow],
            by simpa [pathWeight] using hdistance⟩
        · simp at hdistance
  | succ k induction =>
      simp only [stageValue] at hdistance
      let pivot : Fin n := ⟨k, by omega⟩
      rcases min_choice (stageValue weight k (by omega) source target)
          (stageValue weight k (by omega) source pivot +
            stageValue weight k (by omega) pivot target) with h | h <;>
        rw [h] at hdistance
      · obtain ⟨path, hpath, hbound, hweight⟩ := induction (by omega) _ _ _ hdistance
        exact ⟨path, hpath, internalVerticesBelow_mono (Nat.le_succ k) hbound, hweight⟩
      · obtain ⟨_, _, hleftDistance, hrightDistance, hadd⟩ := WithTop.add_eq_coe.mp hdistance
        obtain ⟨left, hleft, hleftBound, hleftWeight⟩ :=
          induction (by omega) _ _ _ hleftDistance.symm
        obtain ⟨right, hright, hrightBound, hrightWeight⟩ :=
          induction (by omega) _ _ _ hrightDistance.symm
        refine ⟨left ++ right.tail, weightedPath_append_tail weight hleft hright,
          internalVerticesBelow_append_tail hleft hright
            (internalVerticesBelow_mono (Nat.le_succ k) hleftBound)
            (internalVerticesBelow_mono (Nat.le_succ k) hrightBound) (by simp [pivot]), ?_⟩
        rw [pathWeight_append_tail weight hleft hright, hleftWeight, hrightWeight,
          ← WithTop.coe_add, hadd]

lemma stageValue_le_nodup {n : Nat} (weight : Fin n → Fin n → WithTop Int)
    (k : Nat) (hk : k ≤ n) {source target : Fin n} {path : List (Fin n)}
    (hpath : IsWeightedPath weight source target path)
    (hnodup : path.Nodup) (hbound : InternalVerticesBelow k path) :
    stageValue weight k hk source target ≤ pathWeight weight path := by
  induction k generalizing source target path with
  | zero =>
      match path, hpath, hbound with
      | [], hpath, _ => exact (hpath.ne_nil rfl).elim
      | [first], hpath, _ | [first, second], hpath, _ =>
          obtain rfl : _ = source := by simpa using hpath.head_eq
          obtain rfl : _ = target := by simpa using hpath.getLast_eq
          simp [stageValue, initialValue, pathWeight]
      | _ :: second :: _ :: _, _, hbound => exact absurd (hbound second (by simp)) (by omega)
  | succ k induction =>
      let pivot : Fin n := ⟨k, by omega⟩
      have hprevious {part : List (Fin n)} (hpart : part.Sublist path)
          (hpivot : ∀ vertex ∈ part.tail.dropLast, vertex ≠ pivot) :
          InternalVerticesBelow k part := fun vertex hvertex =>
        have hinner : part.tail.dropLast.Sublist path.tail.dropLast := by
          simpa using hpart.tail.reverse.tail
        (Nat.le_of_lt_succ (hbound vertex (hinner.subset hvertex))).lt_of_ne
          fun h => hpivot vertex hvertex (Fin.ext h)
      by_cases hpivot : pivot ∈ path.tail.dropLast
      · let index := path.idxOf pivot
        have hindex : index < path.length := List.idxOf_lt_length_iff.mpr
          (List.mem_of_mem_tail (List.mem_of_mem_dropLast hpivot))
        have hget : path[index] = pivot := List.getElem_idxOf hindex
        have hleft : IsWeightedPath weight source pivot (path.take (index + 1)) :=
          hget ▸ hpath.take hindex
        have hright : IsWeightedPath weight pivot target (path.drop index) :=
          hget ▸ hpath.drop hindex
        have hleftSub := List.take_sublist (index + 1) path
        have hrightSub := List.drop_sublist index path
        have hleftNodup := hnodup.sublist hleftSub
        have hrightNodup := hnodup.sublist hrightSub
        calc
          stageValue weight (k + 1) hk source target ≤
              stageValue weight k (by omega) source pivot +
                stageValue weight k (by omega) pivot target := min_le_right _ _
          _ ≤ pathWeight weight (path.take (index + 1)) + pathWeight weight (path.drop index) :=
            add_le_add
              (induction _ hleft hleftNodup (hprevious hleftSub fun _ =>
                internalVertex_ne_target hleft hleftNodup))
              (induction _ hright hrightNodup (hprevious hrightSub fun _ =>
                internalVertex_ne_source hright hrightNodup))
          _ = pathWeight weight path := by
            rw [← pathWeight_append_tail weight hleft hright, List.tail_drop,
              List.take_append_drop]
      · exact (min_le_left _ _).trans (induction (by omega) hpath hnodup
          (hprevious (.refl _) fun _ h heq => hpivot (heq ▸ h)))

lemma stageValue_le_of_noNegativeCycle {n : Nat}
    (weight : Fin n → Fin n → WithTop Int) (hNoCycle : NoNegativeCycle weight)
    (k : Nat) (hk : k ≤ n) {source target : Fin n} {path : List (Fin n)}
    (hpath : IsWeightedPath weight source target path)
    (hbound : InternalVerticesBelow k path) :
    stageValue weight k hk source target ≤ pathWeight weight path := by
  obtain ⟨simple, hsimple, hnodup, hweight, hsubset⟩ :=
    exists_nodup_weight_le_of_noNegativeCycle weight hNoCycle hpath
  refine (stageValue_le_nodup weight k hk hsimple hnodup fun vertex hvertex => ?_).trans hweight
  exact hbound vertex (internal_mem_of_mem_of_ne_endpoints hpath
    (hsubset vertex (List.mem_of_mem_tail (List.mem_of_mem_dropLast hvertex)))
    (internalVertex_ne_source hsimple hnodup hvertex)
    (internalVertex_ne_target hsimple hnodup hvertex))

lemma stageValue_spec {n : Nat} (weight : Fin n → Fin n → WithTop Int)
    (hNoCycle : NoNegativeCycle weight) (k : Nat) (hk : k ≤ n)
    (source target : Fin n) :
    IsStageShortestPathWeight weight k source target
      (stageValue weight k hk source target) := by
  constructor
  · intro path hpath hbound
    exact stageValue_le_of_noNegativeCycle weight hNoCycle k hk hpath hbound
  · by_cases htop : stageValue weight k hk source target = ⊤
    · exact Or.inl htop
    · right
      obtain ⟨distance, hdistance⟩ := WithTop.ne_top_iff_exists.mp htop
      obtain ⟨path, hpath, hbound, hweight⟩ :=
        stageValue_realized weight k hk source target distance hdistance.symm
      exact ⟨path, hpath, hbound, hweight.trans hdistance⟩

end Cslib.Algorithms.Lean.FloydWarshall.Internal
