/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs

open MetaMathlibExt.BitstringEncoding

example : threeColorabilityLineGraphsDec ∈ Cslib.Complexity.NP :=
  threeColorabilityLineGraphs_mem_NP

-- Both lists are empty even when the binary vertex count is large.
example : verify ((2 ^ 30, []), [], []) = true := by decide

-- A single edge and an isolate. The same root certificate cannot rescue a bad coloring.
private def oneEdge (color : ℕ) : Bool :=
  verify ((3, [(1, 0)]), [(0, color)], [(0, 0, 1), (1, 1, 2)])

example : oneEdge 1 = true := by decide
example : oneEdge 0 = false := by decide
example : oneEdge 3 = false := by decide

-- Vertex 1 must receive the same color at both occurrences.
example : verify ((3, [(0, 1), (2, 1)]), [(0, 1), (2, 1)],
    [(0, 0, 1), (1, 1, 2), (2, 2, 3)]) = true := by decide
example : verify ((3, [(0, 1), (2, 1)]), [(0, 1), (2, 0)],
    [(0, 0, 1), (1, 1, 2), (2, 2, 3)]) = false := by decide

-- A valid coloring and root do not excuse a repeated or reversed edge.
example : verify ((2, [(0, 1), (0, 1)]), [(0, 1), (0, 1)],
    [(0, 0, 1), (1, 1, 2)]) = false := by decide
example : verify ((2, [(0, 1), (1, 0)]), [(0, 1), (1, 0)],
    [(0, 0, 1), (1, 1, 2)]) = false := by decide

-- A path with the second edge listed backwards. Repeated records are harmless.
example : checkLine [(0, 1), (2, 1)]
    [(0, 0, 1), (1, 1, 2), (2, 2, 3), (1, 1, 2)] = true := by decide

-- A missing vertex, two copies of one unordered edge, and a spurious adjacency.
example : checkLine [(0, 1)] [(0, 0, 1)] = false := by decide
example : checkLine [(0, 1)] [(0, 0, 1), (1, 1, 0)] = false := by decide
example : checkLine [(0, 1), (1, 2)] [(0, 0, 1), (1, 1, 2), (2, 2, 0)] = false := by decide

-- The malformed row in this certificate for the empty graph fails during decoding.
example : bitDecode (α := List (ℕ × ℕ) × List Row) (delimit [] ++ delimit []) = none := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs
