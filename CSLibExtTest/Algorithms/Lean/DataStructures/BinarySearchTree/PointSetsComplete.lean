/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.PointSetsComplete

/-!
# Tests for binary search tree point sets and touched sets

Positive nonzero test on a 2-node BST serving `[1, 0]` with a revisiting walk (where
`operationCost = 4` strictly exceeds the distinct-touch cost `3`), plus a genuine negative
boundary test where an illegal plan fails `Serves` and its touched set fails to contain
`pointSet [1]`.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.DataStructures.BinarySearchTree.PointSetsComplete

open Cslib.Algorithms.Lean.BinarySearchTree
open Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- Two-node strict BST on `Fin 2` with root `0` and right child `1`. -/
def tree2 : Tree 2 where
  tree := .node (0 : Fin 2) .nil (.node (1 : Fin 2) .nil .nil)
  positive := by decide
  ordered := ⟨trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial,
    ⟨trivial, by decide, trivial⟩⟩
  full := fun key => by
    match key with
    | ⟨0, _⟩ => exact mem_node.mpr (Or.inr (Or.inl rfl))
    | ⟨1, _⟩ => exact mem_node.mpr (Or.inr (Or.inr (mem_node.mpr (Or.inr (Or.inl rfl)))))

/-- Positive nonzero test: serving `[1, 0]` on `tree2` with plan `[[.right, .parent], []]`
has `operationCost = 4`, yields a `TouchTrace` with `pointSet [1, 0] ⊆ touchedSet touches`,
distinct-touch cardinality `3 = (touches.map Finset.card).sum < 4`, and contains `(2, 1)`
and `(1, 2)`. -/
theorem pointSet_touchedSet_positive :
    let requests : List (Fin 2) := [1, 0]
    let plan : List (List Primitive) := [[.right, .parent], []]
    Serves tree2 requests plan tree2 4 ∧
    ∃ touches : List (Finset (Fin 2)),
      TouchTrace tree2 requests plan tree2 touches ∧
      touches.length = 2 ∧
      pointSet requests ⊆ touchedSet touches ∧
      (touchedSet touches).card = (touches.map Finset.card).sum ∧
      (touchedSet touches).card = 3 ∧
      ((2 : ℤ), (1 : ℤ)) ∈ pointSet requests ∧
      ((1 : ℤ), (2 : ℤ)) ∈ pointSet requests := by
  intro requests plan
  let s0 : Cursor 2 := ⟨0, .nil, .node 1 .nil .nil, []⟩
  have hwalk1 : Walk [.right, .parent] s0 s0 [0, 1, 0] :=
    Walk.cons Step.right (Walk.cons Step.parentOfRight (Walk.nil s0))
  have hacc1 : Access tree2 1 [.right, .parent] tree2 :=
    ⟨s0, s0, [0, 1, 0], rfl, rfl, hwalk1, by simp, rfl⟩
  have hacc2 : Access tree2 0 [] tree2 :=
    ⟨s0, s0, [0], rfl, rfl, Walk.nil s0, by simp, rfl⟩
  have hserves : Serves tree2 requests plan tree2 4 :=
    ⟨tree2, 1, hacc1, ⟨tree2, 0, hacc2, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨touches, htrace, hlen, hpt, _, hsub, hcard⟩ :=
    pointSet_touchedSet tree2 tree2 requests plan 4 hserves
  have hcard3 : (touchedSet touches).card = 3 := by
    cases touches with
    | nil => simp [requests] at hlen
    | cons t1 rest =>
        cases rest with
        | nil => simp [requests] at hlen
        | cons t2 rest2 =>
            cases rest2 with
            | cons _ _ => simp [requests] at hlen
            | nil =>
                rcases htrace with ⟨mid, s, t, v1, hpar1, hst1, hw1, _, _, rfl, htrace2⟩
                rcases htrace2 with ⟨mid2, s', t', v2, hpar2, hst2, hw2, _, _, rfl, _⟩
                have hs : s = ⟨0, .nil, .node 1 .nil .nil, []⟩ := by
                  cases s with
                  | mk k l r par =>
                      simp only at hpar1
                      subst hpar1
                      simp only [Cursor.tree, List.foldl_nil, tree2] at hst1
                      injection hst1 with hk hl hr
                      subst hk hl hr
                      rfl
                subst hs
                cases hw1 with
                | cons step1 hw1' =>
                    cases step1
                    cases hw1' with
                    | cons step2 hw1'' =>
                        cases step2
                        cases hw1''
                        have h2 : v2.toFinset.card = 1 := by
                          cases hw2
                          simp
                        rw [hcard]
                        simp [h2]
  have hp1 : ((2 : ℤ), (1 : ℤ)) ∈ pointSet requests :=
    (hpt _).mpr ⟨⟨0, by decide⟩, by decide⟩
  have hp2 : ((1 : ℤ), (2 : ℤ)) ∈ pointSet requests :=
    (hpt _).mpr ⟨⟨1, by decide⟩, by decide⟩
  exact ⟨hserves, touches, htrace, hlen, hsub, hcard, hcard3, hp1, hp2⟩

/-- Genuine negative boundary test: dropping the `Serves` validity hypothesis by using the
empty walk `[]` for request `1` on `tree2` (whose root is `0 ≠ 1`) fails `Serves`, and the
resulting touched set `{ (1, 1) }` fails to contain `pointSet [1] = { (2, 1) }`. -/
theorem pointSet_touchedSet_illegal_plan_fails :
    (¬ ∃ cost : ℕ, Serves tree2 [1] [[]] tree2 cost) ∧
    ¬ (pointSet ([1] : List (Fin 2)) ⊆ touchedSet ([{0}] : List (Finset (Fin 2)))) := by
  constructor
  · rintro ⟨cost, mid, tailCost, hacc, _, _⟩
    rcases hacc with ⟨s, t, visits, hpar, hst, hwalk, hmem, _⟩
    cases hwalk with
    | nil =>
        cases s with
        | mk k l r par =>
            simp only at hpar
            subst hpar
            simp only [Cursor.tree, List.foldl_nil, tree2] at hst
            injection hst with hk _ _
            subst hk
            simp at hmem
  · intro hsub
    have hp : ((2 : ℤ), (1 : ℤ)) ∈ pointSet ([1] : List (Fin 2)) := by
      simp [pointSet]
    have ht := hsub hp
    simp [touchedSet] at ht

end CSLibExtTest.Algorithms.Lean.DataStructures.BinarySearchTree.PointSetsComplete
