/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartiteMemNP

/-! # Sparse certificates for independent sets on total graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite

example : independentSetTotalGraphBipartiteDec ∈ Cslib.Complexity.NP :=
  independentSetTotalGraphBipartite_mem_NP

-- A binary vertex count can be arbitrarily large with no labels at all.
example : Check (2 ^ 100, [], 2 ^ 100) ([], []) := by
  simp [Check, Legal, Labels]

private def cycleEdges : Pairs := [(0, 1), (1, 2), (2, 0)]

-- The root edge has endpoints 0 and 1; vertex 2 represents the edge, and 3 is isolated.
example : Check (4, cycleEdges, 2) ([(2, 0, 1)], [0, 1]) := by
  simp +decide [Check, Legal, Labels, Joined, cycleEdges]

-- Repeated entries of the cover count once.
example : Check (4, cycleEdges, 2) ([(2, 0, 1)], [0, 1, 0]) := by
  simp +decide [Check, Legal, Labels, Joined, cycleEdges]

-- With three vertices, the same cover leaves only one vertex, fewer than `K = 2`.
example : ¬ Check (3, cycleEdges, 2) ([(2, 0, 1)], [0, 1]) := by
  simp +decide [Check, Legal, Labels, Joined, cycleEdges]

-- The same labels cannot certify the path with one incidence missing.
example : ¬ Check (4, [(0, 1), (1, 2)], 2) ([(2, 0, 1)], [0, 1]) := by
  simp +decide [Check, Legal, Labels, Joined]

private def pathEdges : Pairs := [(0, 1), (1, 2), (3, 0), (3, 1), (4, 1), (4, 2)]

-- The root graph is the path 0, 1, 2 with the edge vertices 3 and 4, which are adjacent.
example : Check (5, (3, 4) :: pathEdges, 2) ([(3, 0, 1), (4, 2, 1)], [1, 2, 3]) := by
  simp +decide [Check, Legal, Labels, Joined, pathEdges]

-- Without the edge joining the two edge vertices, the labels are rejected.
example : ¬ Check (5, pathEdges, 2) ([(3, 0, 1), (4, 2, 1)], [1, 2, 3]) := by
  simp +decide [Check, Legal, Labels, Joined, pathEdges]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTotalGraphBipartite
