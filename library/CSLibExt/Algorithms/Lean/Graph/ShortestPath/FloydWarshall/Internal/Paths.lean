/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Basic
import Mathlib.Data.List.Infix

/-!
# Floyd-Warshall path lemmas

Internal list-path operations used by the stage invariant.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloydWarshall.Internal

lemma weightedPath_pair {n : Nat} (weight : Fin n → Fin n → WithTop Int)
    {source target : Fin n} (hedge : weight source target ≠ ⊤) :
    IsWeightedPath weight source target [source, target] :=
  List.isChainFromTo_pair_iff.mpr ⟨hedge, rfl, rfl⟩

lemma pathWeight_cons_of_ne_nil {n : Nat} (weight : Fin n → Fin n → WithTop Int)
    (source : Fin n) {path : List (Fin n)} (hne : path ≠ []) :
    pathWeight weight (source :: path) =
      weight source (path.head hne) + pathWeight weight path := by
  cases path with
  | nil => contradiction
  | cons target rest => rfl

private lemma pathWeight_append_tail_of_join {n : Nat}
    (weight : Fin n → Fin n → WithTop Int) (left right : List (Fin n))
    (hleft : left ≠ []) (hright : right ≠ [])
    (hjoin : left.getLast hleft = right.head hright) :
    pathWeight weight (left ++ right.tail) =
      pathWeight weight left + pathWeight weight right := by
  induction left with
  | nil => contradiction
  | cons first rest induction =>
      cases rest with
      | nil =>
          obtain rfl : first = right.head hright := by simpa using hjoin
          simp [pathWeight, List.cons_head_tail hright]
      | cons second rest =>
          simpa [pathWeight, add_assoc] using congrArg (weight first second + ·)
            (induction (by simp) (by simpa [List.getLast_cons] using hjoin))

lemma pathWeight_append_tail {n : Nat} (weight : Fin n → Fin n → WithTop Int)
    {source pivot target : Fin n} {left right : List (Fin n)}
    (hleft : IsWeightedPath weight source pivot left)
    (hright : IsWeightedPath weight pivot target right) :
    pathWeight weight (left ++ right.tail) =
      pathWeight weight left + pathWeight weight right := by
  apply pathWeight_append_tail_of_join weight left right hleft.ne_nil hright.ne_nil
  rw [hleft.getLast_eq, hright.head_eq]

lemma weightedPath_append_tail {n : Nat} (weight : Fin n → Fin n → WithTop Int)
    {source pivot target : Fin n} {left right : List (Fin n)}
    (hleft : IsWeightedPath weight source pivot left)
    (hright : IsWeightedPath weight pivot target right) :
    IsWeightedPath weight source target (left ++ right.tail) :=
  hleft.append_tail hright

private lemma pathWeight_ne_top_of_isChain {n : Nat}
    (weight : Fin n → Fin n → WithTop Int) (path : List (Fin n))
    (hchain : path.IsChain fun left right => weight left right ≠ ⊤) :
    pathWeight weight path ≠ ⊤ := by
  induction path with
  | nil => simp [pathWeight]
  | cons first rest induction =>
      cases rest with
      | nil => simp [pathWeight]
      | cons second rest =>
          obtain ⟨hedge, htail⟩ := List.isChain_cons_cons.mp hchain
          exact WithTop.add_ne_top.mpr ⟨hedge, induction htail⟩

lemma pathWeight_ne_top {n : Nat} (weight : Fin n → Fin n → WithTop Int)
    {source target : Fin n} {path : List (Fin n)}
    (hpath : IsWeightedPath weight source target path) :
    pathWeight weight path ≠ ⊤ :=
  pathWeight_ne_top_of_isChain weight path hpath.isChain

lemma internalVerticesBelow_mono {n : Nat} {path : List (Fin n)} {k l : Nat}
    (hkl : k ≤ l) (hpath : InternalVerticesBelow k path) :
    InternalVerticesBelow l path :=
  fun vertex hvertex => (hpath vertex hvertex).trans_le hkl

lemma internalVerticesBelow_append_tail {n : Nat} {k : Nat}
    {weight : Fin n → Fin n → WithTop Int} {source pivot target : Fin n}
    {left right : List (Fin n)}
    (hleft : IsWeightedPath weight source pivot left)
    (hright : IsWeightedPath weight pivot target right)
    (hleftBound : InternalVerticesBelow k left)
    (hrightBound : InternalVerticesBelow k right)
    (hpivot : pivot.val < k) :
    InternalVerticesBelow k (left ++ right.tail) := by
  obtain ⟨leftTail, rfl⟩ : ∃ l, left = source :: l :=
    ⟨left.tail, by rw [← hleft.head_eq, List.cons_head_tail]⟩
  obtain ⟨rightTail, rfl⟩ : ∃ l, right = pivot :: l :=
    ⟨right.tail, by rw [← hright.head_eq, List.cons_head_tail]⟩
  intro vertex hvertex
  by_cases hr : rightTail = []
  · exact hleftBound vertex (by simpa [hr] using hvertex)
  · rw [List.tail_cons, List.cons_append, List.tail_cons, List.dropLast_append_of_ne_nil hr,
      List.mem_append] at hvertex
    rcases hvertex with hvertex | hvertex
    · by_cases hp : vertex = pivot
      · exact hp ▸ hpivot
      · refine hleftBound vertex (List.mem_dropLast_of_mem_of_ne_getLast hvertex ?_)
        have hlast := hleft.getLast_eq
        rw [List.getLast_cons (List.ne_nil_of_mem hvertex)] at hlast
        exact fun h => hp (h.trans hlast)
    · exact hrightBound vertex hvertex

lemma internalVertex_ne_source {n : Nat} {weight : Fin n → Fin n → WithTop Int}
    {source target vertex : Fin n} {path : List (Fin n)}
    (hpath : IsWeightedPath weight source target path) (hnodup : path.Nodup)
    (hvertex : vertex ∈ path.tail.dropLast) : vertex ≠ source := by
  rintro rfl
  obtain ⟨rest, rfl⟩ : ∃ l, path = vertex :: l :=
    ⟨path.tail, by rw [← hpath.head_eq, List.cons_head_tail]⟩
  exact (List.nodup_cons.mp hnodup).1 (List.mem_of_mem_dropLast hvertex)

lemma internalVertex_ne_target {n : Nat} {weight : Fin n → Fin n → WithTop Int}
    {source target vertex : Fin n} {path : List (Fin n)}
    (hpath : IsWeightedPath weight source target path) (hnodup : path.Nodup)
    (hvertex : vertex ∈ path.tail.dropLast) : vertex ≠ target := by
  rintro rfl
  have hdrop : vertex ∈ path.dropLast := List.mem_of_mem_tail (by rwa [List.tail_dropLast])
  rw [← List.dropLast_append_getLast hpath.ne_nil, hpath.getLast_eq] at hnodup
  exact (List.nodup_append.mp hnodup).2.2 _ hdrop _ (by simp) rfl

lemma internal_mem_of_mem_of_ne_endpoints {n : Nat}
    {weight : Fin n → Fin n → WithTop Int} {source target vertex : Fin n}
    {path : List (Fin n)} (hpath : IsWeightedPath weight source target path)
    (hmem : vertex ∈ path) (hsource : vertex ≠ source) (htarget : vertex ≠ target) :
    vertex ∈ path.tail.dropLast := by
  obtain ⟨rest, rfl⟩ : ∃ l, path = source :: l :=
    ⟨path.tail, by rw [← hpath.head_eq, List.cons_head_tail]⟩
  have hrest : vertex ∈ rest := (List.mem_cons.mp hmem).resolve_left hsource
  refine List.mem_dropLast_of_mem_of_ne_getLast hrest ?_
  have hlast := hpath.getLast_eq
  rw [List.getLast_cons (List.ne_nil_of_mem hrest)] at hlast
  exact fun h => htarget (h.trans hlast)

end Cslib.Algorithms.Lean.FloydWarshall.Internal
