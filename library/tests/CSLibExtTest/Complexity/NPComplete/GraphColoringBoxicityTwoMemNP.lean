/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.GraphColoringBoxicityTwoMemNP

/-! # Tests for the sparse rectangle and coloring certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringBoxicityTwo

open BitstringEncoding
open GraphColoring (GraphColoringInstance)

example : graphColoringBoxicityTwoDec ∈ Cslib.Complexity.NP := graphColoringBoxicityTwo_mem_NP

private def edge := bitEncode ((3, [(1, 0)], 2) : GraphColoringInstance)

-- The rectangles touch at one corner. Vertex 2 is isolated and needs no row.
private def touching := bitEncode (([(0, 1)],
  [(0, (0, 0), (1, 1)), (1, (1, 1), (2, 2))]) : Cert)

example : verify (edge, touching) = true := by decide

-- Overlap on the first axis alone is insufficient.
example : verify (edge, bitEncode (([(0, 1)],
    [(0, (0, 0), (1, 1)), (1, (1, 2), (2, 2))]) : Cert)) = false := by decide

-- Every edge endpoint must occur in the table.
example : verify (edge, bitEncode (([(0, 1)], [(1, (0, 0), (0, 0))]) : Cert)) = false := by decide

-- A row must intersect itself, ruling out an inverted side even without edges.
example : verify (bitEncode ((1, [], 1) : GraphColoringInstance),
    bitEncode (([], [(0, (1, 0), (0, 0))]) : Cert)) = false := by decide

-- Repeated keys are allowed, but every row for vertex 1 must meet the row for 0.
example : verify (edge, bitEncode (([(0, 1)],
    [(0, (0, 0), (0, 0)), (1, (0, 0), (1, 0)), (1, (1, 0), (1, 0))]) : Cert)) = false := by
  decide

-- An unlisted edge must not be introduced by the rectangles.
example : verify (bitEncode ((2, [], 1) : GraphColoringInstance), bitEncode (([],
    [(0, (0, 0), (0, 0)), (1, (0, 0), (0, 0))]) : Cert)) = false := by decide

-- Intersecting rectangles do not excuse a monochromatic edge.
example : verify (edge, bitEncode (([(0, 0)],
    [(0, (0, 0), (1, 1)), (1, (1, 1), (2, 2))]) : Cert)) = false := by decide

-- A large binary vertex count costs no certificate bits for isolated vertices.
example : verify (bitEncode ((2 ^ 64, [], 1) : GraphColoringInstance),
    bitEncode (([], []) : Cert)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Model, GraphColoring.Verification.ok, GraphColoring.Verification.recs,
    GraphColoring.Verification.allPairs]

-- The color count must be positive and at most the vertex count.
example : verify (bitEncode ((1, [], 0) : GraphColoringInstance),
    bitEncode (([], []) : Cert)) = false := by decide
example : verify (bitEncode ((1, [], 2) : GraphColoringInstance),
    bitEncode (([], []) : Cert)) = false := by decide

-- Malformed input, malformed certificate, and an edge with a missing vertex.
example : verify ([], touching) = false := by decide
example : verify (bitEncode ((1, [], 1) : GraphColoringInstance), []) = false := by decide
example : verify (bitEncode ((2, [(2, 0)], 2) : GraphColoringInstance), touching) = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.GraphColoringBoxicityTwo
