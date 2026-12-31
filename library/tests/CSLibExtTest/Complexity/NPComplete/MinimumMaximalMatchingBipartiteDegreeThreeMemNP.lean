/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeMemNP

/-!
# Tests for the subcubic bipartite matching verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeMemNP

open MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree

example : minimumMaximalMatchingBipartiteDegreeThreeDec ∈ Cslib.Complexity.NP :=
  minimumMaximalMatchingBipartiteDegreeThree_mem_NP

-- A star with mixed orientations is allowed at degree three but not four.
example : subcubic [(1, 0), (0, 2), (3, 0)] = true := by decide
example : subcubic [(1, 0), (0, 2), (3, 0), (0, 4)] = false := by decide

-- On a path of three edges the middle edge dominates, but the first does not.
example : dominates [(0, 1), (1, 2), (2, 3)] [(1, 2)] = true := by decide
example : dominates [(0, 1), (1, 2), (2, 3)] [(0, 1)] = false := by decide

-- A pair outside the instance does not count, even when it meets every edge.
example : dominates [(0, 1)] [(1, 2)] = false := by decide

private def oneEdge (k : ℕ) := ((2, [(0, 1)], k) : ℕ × List (ℕ × ℕ) × ℕ)

example : Check (oneEdge 1) ([(0, 1)], [0]) := by decide
example : ¬Check (oneEdge 1) ([(0, 1)], [0, 1]) := by decide
example : ¬Check (oneEdge 0) ([(0, 1)], [0]) := by decide
example : ¬Check (oneEdge 2) ([(0, 1)], [0]) := by decide

end CSLibExtTest.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeMemNP
