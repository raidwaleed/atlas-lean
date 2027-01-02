/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespanMemNP

/-! # Tests of the tagged unit-job verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode delimit)

private def twoJobs (arcs : List (ℕ × ℕ)) : Instance :=
  ((2, [[(1, [1, 2])], [(1, [1])]], 2), arcs)

-- The indices in the arcs are positions, not tags. A start at `K - 1` is allowed.
example : check (twoJobs [(0, 1)]) [(3, 1, 0), (7, 1, 1)] = true := by decide

-- At equal start times different machines work, but only without the precedence arc.
example : check (twoJobs []) [(1, 2, 0), (2, 1, 0)] = true := by decide
example : check (twoJobs [(0, 1)]) [(1, 2, 0), (2, 1, 0)] = false := by decide
example : check (twoJobs [(0, 2)]) [(1, 2, 0), (2, 1, 1)] = false := by decide

-- Equal assignments cannot be hidden by repeating a tag or using the boundary tag.
example : check (twoJobs []) [(1, 1, 0), (2, 1, 0)] = false := by decide
example : check (twoJobs []) [(1, 1, 0), (1, 1, 0)] = false := by decide
example : check (twoJobs []) [(1, 1, 0), (0, 1, 0)] = false := by decide

-- Ineligible machine, missed deadline and missing entry.
example : check (twoJobs []) [(1, 1, 0), (2, 2, 1)] = false := by decide
example : check (twoJobs []) [(1, 1, 0), (2, 1, 2)] = false := by decide
example : check (twoJobs []) [(1, 1, 0)] = false := by decide

-- Even an unused eligible machine must be in range. Each job needs exactly one unit operation.
example : check ((1, [[(1, [1, 2])]], 1), []) [(1, 1, 0)] = false := by decide
example : check ((1, [[(2, [1])]], 2), []) [(1, 1, 0)] = false := by decide
example : check ((1, [[]], 1), []) [(1, 1, 0)] = false := by decide

-- An empty instance needs no time, but still needs a machine.
example : check ((1, [], 0), []) [] = true := by decide
example : check ((0, [], 0), []) [] = false := by decide

-- The frame `[true]` is incomplete in either component of the encoded pair.
example : bitDecode (α := Instance × List Entry) (delimit [true] ++ []) = none := by decide
example : bitDecode (α := Instance × List Entry)
    (delimit (bitEncode (((1, [], 0), []) : Instance)) ++ [true]) = none := by decide

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan
