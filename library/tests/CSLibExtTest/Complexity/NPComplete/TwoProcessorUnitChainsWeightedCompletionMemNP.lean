/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletionMemNP

/-!
# Tests for the unit-chain scheduling verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletion

example : twoProcessorUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  twoProcessorUnitChainsWeightedCompletion_mem_NP

-- No jobs: the empty list of start times is accepted.
example : check ((2, [], 0, []), []) = true := by decide

-- Two simultaneous starts followed by a successor. The zero-weight job still needs a slot.
private abbrev jobs : Input := (2, [(1, 7), (1, 0), (1, 9)], 25, [(0, 2)])

example : check (jobs, [0, 0, 1]) = true := by decide

-- The same schedule costs 25, so it fails a threshold of 24.
example : check ((2, [(1, 7), (1, 0), (1, 9)], 24, [(0, 2)]), [0, 0, 1]) = false := by decide

-- Omitting a job's start time cannot hide it: the missing entry counts as zero, which breaks the
-- order here.
example : check (jobs, [0, 0]) = false := by decide

-- Three distinct jobs cannot share a slot, even when the whole schedule costs zero.
example : check ((2, [(1, 0), (1, 0), (1, 0)], 0, []), [0, 0, 0]) = false := by decide

-- A fork is not a disjoint union of chains.
example : check ((2, [(1, 0), (1, 0), (1, 0)], 0, [(0, 1), (0, 2)]), [0, 1, 1]) = false := by
  decide

-- Neither is a join.
example : check ((2, [(1, 0), (1, 0), (1, 0)], 0, [(0, 2), (1, 2)]), [0, 0, 1]) = false := by
  decide

-- A chain of three jobs must list its transitive pair.
example : check ((2, [(1, 0), (1, 0), (1, 0)], 0, [(0, 1), (1, 2)]), [0, 1, 2]) = false := by
  decide

example : check ((2, [(1, 0), (1, 0), (1, 0)], 0, [(0, 1), (1, 2), (0, 2)]), [0, 1, 2]) = true := by
  decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletion
