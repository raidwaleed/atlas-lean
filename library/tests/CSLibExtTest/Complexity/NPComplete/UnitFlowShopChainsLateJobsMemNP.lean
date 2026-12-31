/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobsMemNP

/-!
# Tests for the unit flow shop verifier with a late-job budget

Check the decision problem's NP statement, the deadline and precedence boundaries, invalid
chain data, a machine slot used twice, and an input that decodes to no instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopChainsLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs

example : unitFlowShopChainsLateJobsDec ∈ Cslib.Complexity.NP := unitFlowShopChainsLateJobs_mem_NP

-- An empty shop needs no exceptions.
example : Valid ([], [], 0) [] [] [] := by decide

-- Both operations of the first job precede the second job. Only the latter finishes late.
example : Valid ([2, 3], [(0, 1)], 1) [0, 2] [1, 3] [3] := by decide

example : ¬ Valid ([2, 3], [(0, 1)], 0) [0, 2] [1, 3] [3] := by decide

example : ¬ Valid ([2, 3], [(0, 1)], 1) [0, 2] [1, 3] [1] := by decide

-- Overlap between machines is allowed unless a chain forbids it.
example : Valid ([2, 3], [], 0) [0, 1] [1, 2] [] := by decide

example : ¬ Valid ([2, 3], [(0, 1)], 0) [0, 1] [1, 2] [] := by decide

-- A missing endpoint and a fork are invalid even when the listed jobs all finish on time.
example : ¬ Valid ([2], [(0, 1)], 0) [0] [1] [] := by decide

example : ¬ Valid ([2, 4, 5], [(0, 1), (0, 2)], 0) [0, 2, 3] [1, 3, 4] [] := by decide

-- Two operations cannot share a slot on either machine.
example : ¬ Valid ([5, 5], [], 0) [2, 2] [3, 4] [] := by decide

example : ¬ Valid ([5, 5], [], 0) [0, 1] [2, 2] [] := by decide

example : unitFlowShopChainsLateJobsDec [true] = false := by
  have h : bitDecode (α := Input) [true] = none := rfl
  simp [unitFlowShopChainsLateJobsDec, h]

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopChainsLateJobsMemNP
