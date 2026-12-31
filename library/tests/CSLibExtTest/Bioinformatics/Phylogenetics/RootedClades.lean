/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.RootedClades

/-!
# One label and a root with three children
-/

open Cslib.Bioinformatics.Phylogenetics RootedClades

example {V : Type*} [Finite V] (T : LabelledRootedTree 1 V) :
    (∀ v, v = T.root) ∧ T.nontrivialClades = ∅ := by
  obtain ⟨_, _, h⟩ := internal_card_bounds_of_pos T le_rfl
  obtain ⟨_, _, _, _, _, _, _, _, h'⟩ := clade_injective_and_card_of_pos T le_rfl
  exact ⟨(h rfl).1, (h' rfl).2⟩

-- No upper bound of two on the number of children is needed.
private def threeLeafStar : LabelledRootedTree 3 (Option (Fin 3)) where
  graph := ⟨fun v w => v = none ∧ w ≠ none⟩
  root := none
  isRootedTree := Digraph.isRootedTree_iff.mpr ⟨fun _ h => h.2 rfl,
    fun v hv => ⟨none, ⟨rfl, hv⟩, fun _ h => h.1⟩,
    fun v => by
      cases v with
      | none => exact .refl
      | some i => exact .single ⟨rfl, by simp⟩⟩
  leaf := some
  leaf_injective := Option.some_injective _
  forall_not_adj_iff := by
    rintro (_ | i)
    · exact ⟨fun h => (h (some 0) ⟨rfl, by simp⟩).elim, by rintro ⟨j, hj⟩; cases hj⟩
    · exact ⟨fun _ => ⟨i, rfl⟩, fun _ _ h => by cases h.1⟩
  exists_two_children := fun _ ⟨_, h⟩ =>
    ⟨some 0, some 1, by decide, ⟨h.1, by simp⟩, ⟨h.1, by simp⟩⟩

example : threeLeafStar.nontrivialClades = {Finset.univ} := by
  obtain ⟨_, _, _, himage, _, _, hroot, _⟩ := clade_injective_and_card threeLeafStar
  have hI : {v | ∃ w, threeLeafStar.graph.Adj v w} = {threeLeafStar.root} := by
    ext v
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨some 0, h, by simp⟩⟩
  rw [himage, hI, Set.image_singleton, hroot]

example : Nat.card (Option (Fin 3)) ≤ 5 := (internal_card_bounds threeLeafStar).2.2.1
