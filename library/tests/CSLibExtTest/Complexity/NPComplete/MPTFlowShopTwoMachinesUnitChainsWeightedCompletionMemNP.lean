/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionMemNP

/-! # Tests of the MPT flow-shop certificate conditions -/

namespace CSLibExtTest.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

open MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

example : mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  mptFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP

-- An empty machine set allows both jobs to run in the same slot.
example : check (([[]], [3, 5], [], 8), [[0, 1], [0, 1]]) = true := by decide

-- Even an empty shop needs a stage; no weight or row is required.
example : check (([[1]], [], [], 0), []) = true := by decide
example : check (([], [], [], 0), []) = false := by decide

-- A zero-weight job still cannot precede itself.
example : check (([[0]], [0], [(0, 0)], 0), [[0, 1]]) = false := by decide

-- Sharing even one machine rules out simultaneous starts across different stages.
example : check (([[0], [0, 1]], [1, 1], [], 5), [[0, 1, 2], [1, 2, 3]]) = false := by decide
example : check (([[0], [1]], [1, 1], [], 5), [[0, 1, 2], [1, 2, 3]]) = true := by decide

-- The chain is respected, and the cost `3 * 1 + 5 * 2` is allowed exactly up to the bound.
example : check (([[1]], [3, 5], [(0, 1)], 13), [[0, 1], [1, 2]]) = true := by decide
example : check (([[1]], [3, 5], [(0, 1)], 12), [[0, 1], [1, 2]]) = false := by decide

-- Repeated arcs cannot hide behind equal endpoints, nor can a certificate skip a job.
example : check (([[1]], [3, 5], [(0, 1), (0, 1)], 13), [[0, 1], [1, 2]]) = false := by decide
example : check (([[1]], [3, 5], [], 13), [[0, 1]]) = false := by decide

-- Two stages with the same machines are rejected, however their lists are written.
example : check (([[0, 1], [1, 0, 1]], [], [], 0), []) = false := by decide
example : check (([[0, 1], [1]], [], [], 0), []) = true := by decide

end CSLibExtTest.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion
