/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraphMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph

example : minimumKEdgeConnectedSubgraphDec ∈ Cslib.Complexity.NP :=
  minimumKEdgeConnectedSubgraph_mem_NP

/-- The two ways round a triangle certify connectivity two, even when some steps run
opposite to the orientations in the edge list. -/
example : valid (3, [(0, 1), (1, 2), (2, 0)], 2, 3)
    ([(0, 1), (1, 2), (2, 0)],
      [[], [[(0, 1)], [(0, 2), (2, 1)]], [[(0, 2)], [(0, 1), (1, 2)]]]) := by
  decide

/-- A listed edge must be an input edge. -/
example : ¬ valid (3, [(0, 1), (1, 2)], 1, 2)
    ([(0, 1), (0, 2)], [[], [[(0, 1)]], [[(0, 2)]]]) := by
  decide

/-- An input edge list that repeats an edge in the opposite orientation is rejected. -/
example : ¬ valid (2, [(0, 1), (1, 0)], 1, 1) ([(0, 1)], [[], [[(0, 1)]]]) := by
  decide

/-- Distinct routes cannot share an edge even if they traverse it in opposite directions. -/
example : ¬ fan [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] 2 3
    [[(0, 1), (1, 2), (2, 3)], [(0, 2), (2, 1), (1, 3)]] := by
  unfold fan route unordered
  decide

/-- Repeating a route cannot compensate for an omitted one. -/
example : ¬ fan [(0, 1)] 2 1 [[(0, 1)], [(0, 1)]] := by
  unfold fan route unordered
  decide

/-- The entry of a vertex must have `K` routes. -/
example : ¬ fan [(0, 1)] 2 1 [[(0, 1)]] := by
  unfold fan route unordered
  decide

/-- A route must start at `0`, and its steps must be consecutive. -/
example : ¬ route [(0, 1), (1, 2), (2, 3)] 3 [(1, 2), (2, 3)] ∧
    ¬ route [(0, 1), (1, 2), (2, 3)] 3 [(0, 1), (2, 3)] := by
  unfold route unordered
  decide

end MetaMathlibExt.Complexity.NPComplete.MinimumKEdgeConnectedSubgraph
