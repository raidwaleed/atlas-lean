/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PathwidthMemNP

/-!
# Tests for sparse pathwidth certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthMemNP

open MetaMathlibExt.Complexity.NPComplete.Pathwidth
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs (PathwidthChordalGraphsInstance)

-- A path uses two slots. Its endpoints may reuse one slot at disjoint times.
private def path : PathwidthChordalGraphsInstance := (3, [(0, 1), (1, 2)], 1)

private def rows : List Row := [(0, 0, 0, 1), (1, 1, 1, 2), (2, 0, 2, 2)]

example : check path rows = true := by decide

-- No row is needed for an isolated vertex, even with a large binary vertex count.
example : check (2 ^ 24, [], 1) [] = true := by decide

-- Reject a slot collision, a missing endpoint, a gap across an edge and inconsistent intervals.
example : check path [(0, 0, 0, 1), (1, 0, 1, 2), (2, 1, 2, 2)] = false := by decide
example : check path rows.tail = false := by decide
example : check path [(0, 0, 0, 0), (1, 1, 1, 2), (2, 0, 2, 2)] = false := by decide
example : check path ((1, 1, 1, 1) :: rows) = false := by decide

-- A triangle can use three simultaneous slots only if the supplied bound permits slot 2.
private def triangle (k : ℕ) : PathwidthChordalGraphsInstance := (3, [(0, 1), (1, 2), (2, 0)], k)

private def cliqueRows : List Row := [(0, 0, 0, 0), (1, 1, 0, 0), (2, 2, 0, 0)]

example : check (triangle 2) cliqueRows = true := by decide
example : check (triangle 1) cliqueRows = false := by decide

-- A reversed duplicate is malformed even though the intervals cover both orientations.
example : check (3, [(0, 1), (1, 0)], 1) rows = false := by decide
example : check (1, [], 0) [] = false := by decide

example : pathwidthDec ∈ Cslib.Complexity.NP := pathwidth_mem_NP

-- The empty string encodes no instance.
example : pathwidthDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.PathwidthMemNP
