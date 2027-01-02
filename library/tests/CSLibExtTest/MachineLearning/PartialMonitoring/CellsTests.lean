/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PartialMonitoring.Cells

/-!
# Tests for cells and neighbours in partial monitoring

The examples hold for every game with $k$ actions, $d$ outcomes and a signal alphabet:

* every cell has affine dimension at most $d - 1$; this example assumes $d \ge 1$;
* with one outcome there are no neighbours;
* two actions with the same loss row have the same cell and are not neighbours;
* both actions of a pair are incident to it;
* in a game with two actions, where the second action has loss $1$ and the first loss $0$ at every
  outcome, the second action is dominated.
-/

namespace Cslib.MachineLearning.PartialMonitoring.CellsTest

open Cslib.MachineLearning.PartialMonitoring Matrix

variable {k d : ℕ} {Sig : Type}

/-- In a game with $d \ge 1$ outcomes, the cell of every action has affine dimension at most
$d - 1$. -/
example [NeZero d] (G : Game k d Sig) (a : Fin k) :
    Module.finrank ℝ (vectorSpan ℝ (G.cell a)) ≤ d - 1 :=
  G.finrank_vectorSpan_cell_le a

/-- A game with a single outcome has no neighbours. -/
example (G : Game k 1 Sig) (a b : Fin k) : ¬ G.AreNeighbours a b :=
  G.not_areNeighbours_of_card_eq_one rfl a b

/-- In a game, two actions with the same loss row have the same cell and are not neighbours. -/
example (G : Game k d Sig) (a b : Fin k) (h : G.loss a = G.loss b) :
    G.cell a = G.cell b ∧ ¬ G.AreNeighbours a b :=
  ⟨G.cell_eq_of_loss_eq h, G.not_areNeighbours_of_loss_eq h⟩

/-- In a game, both actions of a pair belong to the set of actions incident to the pair. -/
example (G : Game k d Sig) (a b : Fin k) : a ∈ G.incident a b ∧ b ∈ G.incident a b :=
  ⟨G.left_mem_incident a b, G.right_mem_incident a b⟩

/-- In a game with two actions and any feedback table, where the first action has loss $0$ and the
second action loss $1$ at every outcome, the second action is dominated: its cell is empty. -/
example (Φ : Fin 2 → Fin d → Sig) :
    (⟨fun a _ ↦ if a = 0 then 0 else 1, Φ⟩ : Game 2 d Sig).IsDominated 1 := by
  refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
  have h := hu.2 0
  have hsum : ∑ i, u i = 1 := hu.1.2
  simp only [dotProduct, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, one_mul, ite_true,
    zero_mul, Finset.sum_const_zero] at h
  linarith

end Cslib.MachineLearning.PartialMonitoring.CellsTest
