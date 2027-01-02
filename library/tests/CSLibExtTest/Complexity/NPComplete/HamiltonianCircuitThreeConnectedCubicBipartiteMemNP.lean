/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteMemNP

/-! # Checks for the listed tour and the two-vertex deletion test -/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

example : hamiltonianCircuitThreeConnectedCubicBipartiteDec ∈ Cslib.Complexity.NP :=
  hamiltonianCircuitThreeConnectedCubicBipartite_mem_NP

private def square : Rows := [(0, 1), (1, 2), (2, 3), (3, 0)]
private def around : List ℕ := [0, 1, 2, 3]

-- The cycle alone has a tour but deleting opposite vertices separates the other two.
example : Circuit square around ∧ ¬ Robust square around := by
  unfold Circuit Robust
  decide

-- Both diagonals are needed, and their orientation is irrelevant.
example : Robust ((2, 0) :: (1, 3) :: square) around ∧ ¬ Robust ((2, 0) :: square) around := by
  unfold Robust
  constructor <;> decide

example : Cubic ((2, 0) :: (1, 3) :: square) around ∧ ¬ Cubic square around := by
  unfold Cubic
  decide

-- A repeated vertex, a missing vertex or a number that is no vertex invalidates the tour.
example : Permutation 4 around ∧ ¬ Permutation 4 [0, 1, 2, 2] ∧ ¬ Permutation 4 [0, 1, 2] ∧
    ¬ Permutation 4 [0, 1, 2, 4] := by
  unfold Permutation
  decide

private def utility : HamiltonianCycleUndirected.HamiltonianCycleUndirectedInstance :=
  (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)])

-- The complete bipartite graph with three vertices on each side is a yes-instance; the same tour
-- is rejected when a vertex of the other side joins the colour class.
example : Check utility ([0, 3, 1, 4, 2, 5], [0, 1, 2]) ∧
    ¬ Check utility ([0, 3, 1, 4, 2, 5], [0, 1, 2, 3]) := by
  unfold Check HamiltonianCycleUndirected.WellFormed Permutation Circuit Robust Cubic
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h.2.2.2.2.2.2 ?_⟩ <;> decide

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
