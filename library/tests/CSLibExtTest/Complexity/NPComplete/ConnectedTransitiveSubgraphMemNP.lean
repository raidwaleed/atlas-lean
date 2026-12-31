/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ConnectedTransitiveSubgraphMemNP

/-! # Tests of the arc and rank certificates for CONNECTED TRANSITIVE SUBGRAPH -/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph

example : connectedTransitiveSubgraphDec ∈ Cslib.Complexity.NP :=
  connectedTransitiveSubgraph_mem_NP

-- Input order is immaterial. Keep one of two opposite arcs; reach the root against its direction.
example : accepts ((2, [(1, 0), (0, 1)], 1), [(0, 1)], [(0, 0), (1, 1)]) := by decide

-- Reject a repeated input arc even when the retained list has no duplicates.
example : ¬ accepts ((2, [(0, 1), (0, 1)], 1), [(0, 1)], [(0, 0), (1, 1)]) := by decide

-- A repeated retained arc cannot count twice towards the threshold.
example : ¬ accepts ((2, [(1, 0), (0, 1)], 2), [(0, 1), (0, 1)], [(0, 0), (1, 1)]) := by decide

-- Retaining a composable pair without its shortcut fails even with valid ranks.
example : ¬ accepts ((3, [(0, 1), (1, 2)], 2), [(0, 1), (1, 2)],
    [(0, 0), (1, 1), (2, 2)]) := by decide

-- A second component cannot use a local minimum of the ranks as another root.
example : ¬ accepts ((4, [(0, 1), (2, 3)], 2), [(0, 1), (2, 3)],
    [(0, 0), (1, 1), (2, 0), (3, 1)]) := by decide

-- Repeating a vertex instead of including an isolated one fails the table's key check.
example : ¬ accepts ((3, [(0, 1)], 1), [(0, 1)], [(0, 0), (1, 1), (1, 2)]) := by decide

end MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph
