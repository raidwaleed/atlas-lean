/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairsMemNP

/-! # Tests for the shortest path with forbidden pairs verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs

example : shortestPathWithForbiddenPairsDec ∈ Cslib.Complexity.NP :=
  shortestPathWithForbiddenPairs_mem_NP

private def run (i : ShortestPathWithForbiddenPairsInstance) (p : List ℕ) : Bool :=
  decide (Accepts i p)

-- The one-vertex path needs no edge. A repeated endpoint in a forbidden pair is harmless.
example : run (1, [], [(0, 0)], 0, 0, 1) [] = true := by decide
example : run (1, [], [], 0, 0, 0) [] = false := by decide

-- The first edge is listed in reverse. Two steps fit exactly, but one does not suffice.
example : run (3, [(1, 0), (1, 2)], [], 0, 2, 2) [1] = true := by decide
example : run (3, [(1, 0), (1, 2)], [], 0, 2, 1) [1] = false := by decide
example : run (3, [(1, 0), (1, 2)], [], 0, 2, 2) [] = false := by decide

-- Forbidden pairs cover both endpoints as well as the interior.
example : run (3, [(1, 0), (1, 2)], [(1, 2)], 0, 2, 2) [1] = false := by decide
example : run (2, [(0, 1)], [(0, 1)], 0, 1, 1) [] = false := by decide

-- A single stationary step in the interior disappears when repetitions are removed.
example : run (2, [(0, 1)], [], 0, 1, 2) [0] = true := by decide

-- A closed walk is not a path: removing repetitions drops its first vertex.
example : run (2, [(0, 1)], [], 0, 0, 2) [1] = false := by decide

-- The interior vertex may be larger than both endpoints.
example : run (3, [(0, 2), (2, 1)], [], 0, 1, 2) [2] = true := by decide

-- Reversed duplicates are rejected.
example : run (2, [(0, 1), (1, 0)], [], 0, 1, 1) [] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs
