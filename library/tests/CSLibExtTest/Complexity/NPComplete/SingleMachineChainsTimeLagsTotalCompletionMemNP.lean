/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletionMemNP

/-!
# Tests for the single-machine chain certificate
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion

example : singleMachineChainsTimeLagsTotalCompletionDec ∈ Cslib.Complexity.NP :=
  singleMachineChainsTimeLagsTotalCompletion_mem_NP

-- Keep the full schedules (start, finish, ready, running total) but supply only starts.
private def starts (rows : List (List (ℕ × ℕ × ℕ × ℕ))) : Table :=
  rows.map fun row => row.map Prod.fst

-- The second chain runs during the lag. Completions in chain order are 1, 3, 2.
private def interleaved : Table := starts
  [[(0, 1, 2, 0), (2, 3, 0, 1), (0, 0, 0, 4)],
   [(1, 2, 0, 4), (0, 0, 0, 6)], [(0, 0, 0, 6)]]

example : check ([[1, 1], [1]], 1, 6) interleaved = true := by decide

example : check ([[1, 1], [1]], 2, 6) interleaved = false := by decide

example : check ([[1, 1], [1]], 1, 5) interleaved = false := by decide

-- All sums check out, but the two jobs overlap.
example : check ([[1], [1]], 0, 2) (starts
    [[(0, 1, 0, 0), (0, 0, 0, 1)], [(0, 1, 0, 1), (0, 0, 0, 2)], [(0, 0, 0, 2)]]) = false := by
  decide

-- Omitting the middle interval cannot make the verifier skip a job.
example : check ([[1, 1, 1]], 0, 6) [[0, 1, 2]] = true := by decide
example : check ([[1, 1, 1]], 0, 6) [[(0, 1), (2, 3)].map Prod.fst] = false := by decide

-- Zero-duration jobs can coincide. No positive start or completion is required.
example : check ([[0, 0]], 0, 0) [] = true := by decide

example : check ([[]], 0, 0) [] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion
