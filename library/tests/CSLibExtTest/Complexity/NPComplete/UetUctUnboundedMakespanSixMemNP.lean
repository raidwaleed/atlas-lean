/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UetUctUnboundedMakespanSixMemNP

/-! # Tests for the six-slot UET-UCT verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix

open MetaMathlibExt.BitstringEncoding
open UetUctScheduling (UetUctSchedulingInstance)

example : uetUctUnboundedMakespanSixDec ∈ Cslib.Complexity.NP :=
  uetUctUnboundedMakespanSix_mem_NP

private def twoJobs (arcs : List (ℕ × ℕ)) : UetUctSchedulingInstance :=
  (2, [1, 1], arcs, 6)

-- In consecutive slots a dependency is allowed only on a shared processor.
example : check (twoJobs [(0, 1)], [0, 1], [4, 5], [0, 0]) = true := by decide
example : check (twoJobs [(0, 1)], [0, 1], [4, 5], [0, 1]) = false := by decide
example : check (twoJobs [(0, 1)], [0, 1], [3, 5], [0, 1]) = true := by decide

-- Distinct simultaneous jobs cannot share a processor or hide a collision by repeating an index.
example : check (twoJobs [], [0, 1], [0, 0], [1, 1]) = false := by decide
example : check (twoJobs [], [0, 0], [0, 0], [1, 1]) = false := by decide
example : check (twoJobs [], [0, 1], [0, 0], [1, 0]) = true := by decide

-- Missing start times default to zero, but the indices must list every job in order.
example : check (twoJobs [], [0, 1], [], [1, 0]) = true := by decide
example : check (twoJobs [], [1, 0], [], [1, 0]) = false := by decide

-- Even a missing predecessor that would default to slot zero must be rejected.
example : check (twoJobs [(2, 1)], [0, 1], [0, 2], [0, 1]) = false := by decide
example : check (twoJobs [(0, 1), (1, 0)], [0, 1], [0, 2], [0, 1]) = false := by decide
-- Reject a missed deadline and an undecodable input.
example : check (twoJobs [], [0, 1], [0, 6], [0, 1]) = false := by decide
example : uetUctUnboundedMakespanSixDec [true] = false := by rfl

-- The single bit `false` is another binary payload for two processors.
example :
    (bitDecode (delimit [false] ++ bitEncode (([1, 1], [], 6) : List ℕ × List (ℕ × ℕ) × ℕ))).any
      (fun i => check (i, [0, 1], [0, 0], [0, 1])) = true := by decide

-- A feasible serial schedule does not waive the processor-count or makespan restriction.
example : check ((1, [1, 1], [], 6), [0, 1], [0, 1], [0, 0]) = false := by decide
example : check ((2, [1, 1], [], 5), [0, 1], [0, 1], [0, 0]) = false := by decide

-- An empty schedule suffices when there are no jobs.
example : check ((1, [], [], 6), [], [], []) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix
