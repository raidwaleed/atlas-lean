/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeMemNP

/-! # Tests for the FIREFIGHTER certificate check -/

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree

example : firefighterMaxDegreeThreeTreeDec ∈ Cslib.Complexity.NP :=
  firefighterMaxDegreeThreeTree_mem_NP

-- No defence is needed on a single vertex.
example : check (1, [], 0, 1) ([0], []) = true := by decide

-- Starting in the middle, defending 0 leaves the other endpoint burning.
example : check (3, [(0, 1), (1, 2)], 1, 2) ([1, 0, 1], [0]) = true := by decide

example : run (3, [(0, 1), (1, 2)], 1, 2) [0] = ([1, 2], [1, 2]) := by decide

-- That strategy does not meet the stricter budget.
example : check (3, [(0, 1), (1, 2)], 1, 1) ([1, 0, 1], [0]) = false := by decide

-- The fire has to be run until it can no longer spread.
example : check (3, [(0, 1), (1, 2)], 1, 2) ([1, 0, 1], []) = false := by decide

-- Entries that are burning (1) or are not vertices (7) are skipped together with their round.
example : check (3, [(0, 1), (1, 2)], 1, 2) ([1, 0, 1], [1, 7]) = false := by decide

example : check (3, [(0, 1), (1, 2)], 1, 2) ([1, 0, 1], [1, 7, 0]) = true := by decide

-- The ranks have to decrease towards the root.
example : check (3, [(0, 1), (1, 2)], 1, 2) ([0, 0, 1], [0]) = false := by decide

-- A repeated edge can give the right list length, but no certificate works.
example (c : Cert) : ¬ check (3, [(0, 1), (0, 1)], 0, 3) c = true := by
  intro h
  have bad : ([(0, 1), (0, 1)] : List (ℕ × ℕ)).Nodup := (sound h).1.1.1
  simp at bad

-- Even with the right number of distinct edges, a star with four leaves fails.
example (c : Cert) : ¬ check (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 0, 5) c = true := by
  classical
  intro h
  have bound := (sound h).1.2.2.1 0
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at bound
  apply bound.not_gt
  refine Finset.three_lt_card.mpr ⟨1, ?_, 2, ?_, 3, ?_, 4, ?_, by decide⟩
  all_goals
    rw [SimpleGraph.mem_neighborFinset, ← linked_iff]
    simp [Linked]

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree
