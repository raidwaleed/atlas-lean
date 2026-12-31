/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexMemNP

/-!
# Tests for FEEDBACK VERTEX SET on star convex bipartite graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetStarConvexMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance Graph)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex

-- The four-cycle `0 - 1 - 2 - 3 - 0`, with the side `{0, 2}` and centre `0`.
private def square (k : ℕ) : FeedbackVertexSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)], k)

example : starCheck (square 1) ([0, 2], 0) = true := by decide

example : IsStarConvex (Graph (square 1)) :=
  (starCheck_sound (s := ([0, 2], 0)) (by decide)).1

-- Deleting 0 leaves a path; the two singleton cuts isolate its two edges.
example : verify (square 1, ([0, 2], 0), [0], [[1], [3]]) = true := by decide

-- One cut is missing, or the cycle is intact, or the deletion exceeds the budget.
example : verify (square 1, ([0, 2], 0), [0], [[1]]) = false := by decide

example : verify (square 1, ([0, 2], 0), [], [[0], [1], [2], [3]]) = false := by decide

example : verify (square 1, ([0, 2], 0), [0, 2], []) = false := by decide

-- A lone centre needs no edges or cuts. A repeated edge in either order is malformed.
example : verify ((1, [], 1), ([0], 0), [], []) = true := by decide

example : verify ((2, [(0, 1), (0, 1)], 1), ([0], 0), [0], []) = false := by decide

example : verify ((2, [(0, 1), (1, 0)], 1), ([0], 0), [0], []) = false := by decide

-- The other side works too, with either of its vertices as the centre.
example : starCheck (square 1) ([1, 3], 3) = true := by decide

-- A zero bound is rejected, and so is a bitstring with a zero bound.
example : starCheck (square 0) ([0, 2], 0) = false := by decide

example : feedbackVertexSetStarConvexDec (bitEncode (square 0)) = false := by
  simp [feedbackVertexSetStarConvexDec, WellFormed, square]

-- A side that some edge does not cross is rejected.
example : starCheck (square 1) ([0, 1], 0) = false := by decide

-- The centre must be on the listed side and be a vertex.
example : starCheck (square 1) ([0, 2], 1) = false := by decide

example : starCheck (square 1) ([0, 2, 7], 7) = false := by decide

-- A vertex off the side of degree one need not see the centre: `2` sees only `1`.
example : starCheck (4, [(2, 1), (3, 0), (3, 1)], 1) ([0, 1], 0) = true := by decide

-- In the six-cycle no centre on the side `{0, 2, 4}` is adjacent to every other vertex.
private def hexagon : FeedbackVertexSetInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)], 1)

example : starCheck hexagon ([0, 2, 4], 0) = false := by decide

example : starCheck hexagon ([0, 2, 4], 2) = false := by decide

example : starCheck hexagon ([1, 3, 5], 1) = false := by decide

-- Neither an instance nor a certificate can be decoded from this string.
example : feedbackVertexSetStarConvexDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetInstance) [true] = none := rfl
  simp [feedbackVertexSetStarConvexDec, h]

example : bitDecode (α := Certificate) [true] = none := rfl

example : feedbackVertexSetStarConvexDec ∈ Cslib.Complexity.NP :=
  feedbackVertexSetStarConvex_mem_NP

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetStarConvexMemNP
