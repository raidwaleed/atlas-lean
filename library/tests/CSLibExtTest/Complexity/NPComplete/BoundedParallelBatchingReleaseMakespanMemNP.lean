/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanMemNP

/-! # Tests of the bounded parallel-batching makespan verifier -/

namespace CSLibExtTest.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespan

example : boundedParallelBatchingReleaseMakespanDec ∈ Cslib.Complexity.NP :=
  boundedParallelBatchingReleaseMakespan_mem_NP

private def input (b d : ℕ) : Instance := (b, [(2, 1), (1, 0), (1, 0)], d)

-- The first two jobs share a batch. The last starts at its completion and meets the deadline.
example : check (input 2 4, [(1, 3), (1, 2), (3, 4)]) = true := by decide

-- Starting after the shorter job alone is not enough.
example : check (input 2 4, [(1, 3), (1, 2), (2, 3)]) = false := by decide

-- Capacity, release and deadline violations, respectively.
example : check (input 1 4, [(1, 3), (1, 2), (3, 4)]) = false := by decide
example : check (input 2 4, [(0, 2), (0, 1), (2, 3)]) = false := by decide
example : check (input 2 3, [(1, 3), (1, 2), (3, 4)]) = false := by decide

-- A missing row or a wrong sum must fail even when the reported times fit.
example : check (input 2 4, [(1, 3), (1, 2)]) = false := by decide
example : check (input 2 4, [(1, 2), (1, 2), (3, 4)]) = false := by decide

-- Two spellings of the same start time must not evade the multiplicity check.
example : (bitDecode (α := List Row) (delimit (delimit [false] ++ bitEncode (4 : ℕ)) ++
    bitEncode ([(2, 3), (0, 1)] : List Row))).map (fun r => check (input 1 4, r)) =
    some false := by decide +kernel

example : (bitDecode (α := Instance × List Row) (delimit [] ++ [])).any check = false := by decide

end CSLibExtTest.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanMemNP
