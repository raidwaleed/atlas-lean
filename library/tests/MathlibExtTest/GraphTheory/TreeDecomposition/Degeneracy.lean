/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.TreeDecomposition.Degeneracy

/-! # Tests for degeneracy from tree-width -/

open SimpleGraph

-- The empty graph needs no choice of a graph vertex.
example : (⊤ : SimpleGraph (Fin 0)).IsDegenerate 0 :=
  (hasTreewidthAtMost_top_iff.mpr (by simp : Fintype.card (Fin 0) ≤ 0 + 1)).isDegenerate

-- A bag of size one gives width zero.
example : (⊤ : SimpleGraph (Fin 1)).IsDegenerate 0 :=
  (hasTreewidthAtMost_top_iff.mpr (by simp : Fintype.card (Fin 1) ≤ 0 + 1)).isDegenerate

-- Two bags sharing a vertex cover the three-vertex path.
open Classical in
example {G : SimpleGraph (Fin 3)}
    (h : ∀ v w, G.Adj v w → (v ≠ 2 ∧ w ≠ 2) ∨ (v ≠ 0 ∧ w ≠ 0))
    (W : Finset (Fin 3)) (hW : W.Nonempty) :
    ∃ v ∈ W, (W.filter (fun w ↦ G.Adj v w)).card ≤ 1 := by
  classical
  let X : Bool → Finset (Fin 3) := fun b ↦ if b then {1, 2} else {0, 1}
  have ht : (⊤ : SimpleGraph Bool).IsTree :=
    ⟨connected_top, IsAcyclic.of_card_le_two (by simp)⟩
  have hcover : ∀ v, ∃ i, v ∈ X i := by unfold X; decide
  have hedge (v w : Fin 3) (hvw : G.Adj v w) : ∃ i, v ∈ X i ∧ w ∈ X i := by
    rcases h v w hvw with h | h
    · exact ⟨false, by simp [X]; omega⟩
    · exact ⟨true, by simp [X]; omega⟩
  refine MathlibExt.treewidth_degeneration_vertex G 1 ⊤ X ht (by unfold X; decide) hcover
    hedge ?_ W hW
  intro v
  obtain ⟨i, hi⟩ := hcover v
  rw [induce_top, connected_top_iff]
  exact ⟨⟨i, hi⟩⟩
