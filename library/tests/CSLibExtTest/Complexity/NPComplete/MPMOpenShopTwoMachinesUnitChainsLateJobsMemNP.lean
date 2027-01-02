/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobsMemNP

/-! # Boundary cases for the open-shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs

example : mpmOpenShopTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP :=
  mpmOpenShopTwoMachinesUnitChainsLateJobs_mem_NP

-- A job finishing exactly on its due date is not late.
example : Valid ([[0]], [1], [], 0) [[(0, 0)]] := by decide

-- A late job is counted against the budget.
example : ¬ Valid ([[0]], [0], [], 0) [[(0, 0)]] := by decide

example : Valid ([[0]], [0], [], 1) [[(0, 0)]] := by decide

-- Two jobs with the same due date cannot share a slot of one machine; each position is checked.
example : ¬ Valid ([[0]], [1, 1], [], 0) [[(0, 0)], [(0, 0)]] := by decide

-- The two jobs can run simultaneously on distinct machines, unless linked by precedence.
example : Valid ([[0, 1]], [1, 1], [], 0) [[(0, 0)], [(0, 1)]] := by decide

example : ¬ Valid ([[0, 1]], [1, 1], [(0, 1)], 0) [[(0, 0)], [(0, 1)]] := by decide

-- Duplicate arcs and duplicate machine sets are rejected.
example : Valid ([[0]], [1, 2], [(0, 1)], 0) [[(0, 0)], [(1, 0)]] := by decide

example : ¬ Valid ([[0]], [1, 2], [(0, 1), (0, 1)], 0) [[(0, 0)], [(1, 0)]] := by decide

example : Valid ([[0, 1], [1]], [2], [], 0) [[(0, 0), (1, 1)]] := by decide

example : ¬ Valid ([[0, 1], [1, 0, 1]], [2], [], 0) [[(0, 0), (1, 1)]] := by decide

-- Two operations of one job cannot run at the same time, even on distinct machines.
example : ¬ Valid ([[0, 1], [1]], [2], [], 0) [[(0, 0), (0, 1)]] := by decide

-- Absent entries are read as start time zero on machine zero.
example : Valid ([[0]], [1], [], 0) [] := by decide

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs
