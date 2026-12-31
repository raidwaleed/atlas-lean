/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobsMemNP

/-! # Boundary checks for unit-time open-shop certificates -/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs

example : multiprocessorTaskOpenShopChainsLateJobsDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopChainsLateJobs_mem_NP

-- The first job finishes exactly on its due date. The second has to run later.
private def chained : Inst := (2, [[0, 1]], [([1], 1), ([1], 1)], [(0, 1)], 1)

example : check chained [[0], [1]] = true := by decide

-- Exactly the second job is late, so the same table fails when no late job is allowed.
example : lateJobs chained [[0], [1]] = [1] := by decide

example : check (2, [[0, 1]], [([1], 1), ([1], 1)], [(0, 1)], 0) [[0], [1]] = false := by decide

-- Swapping the slots satisfies the machine restriction but violates the chain.
example : pairCheck chained [[1], [0]] 0 0 1 0 = false := by decide

example : check chained [[1], [0]] = false := by decide

-- A missing row reads as start time zero, which violates the chain here.
example : check chained [[0]] = false := by decide

-- Distinct stages still conflict when they share a machine.
private def shared : Inst := (2, [[0, 1], [1]], [([1, 1], 2), ([1, 1], 2)], [], 1)

example : pairCheck shared [[0, 1], [1, 0]] 0 0 1 1 = false := by decide

example : check shared [[0, 1], [1, 0]] = false := by decide

example : check shared [[0, 1], [2, 3]] = true := by decide

-- One job cannot run its two operations at the same time, even on different machines.
example : check (2, [[0], [1]], [([1, 1], 1)], [], 1) [[0, 0]] = false := by decide

-- Equal machine sets listed in different orders, a repeated arc, a job that precedes itself and
-- an empty job list are rejected.
example : check (2, [[0, 1], [1, 0]], [([1, 1], 2)], [], 1) [[0, 1]] = false := by decide

example : check (2, [[0, 1]], [([1], 1), ([1], 1)], [(0, 1), (0, 1)], 1) [[0], [1]] = false := by
  decide

example : check (2, [[0]], [([1], 1)], [(0, 0)], 1) [[0]] = false := by decide

example : check (2, [[0]], [], [], 0) [] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs
