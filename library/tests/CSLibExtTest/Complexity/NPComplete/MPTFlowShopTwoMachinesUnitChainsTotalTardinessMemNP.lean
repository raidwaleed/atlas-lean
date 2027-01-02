/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardinessMemNP

/-! # Checks for the MPT flow-shop tardiness certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardiness

example : mptFlowShopTwoMachinesUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP :=
  mptFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP

-- Both jobs are due at time one. Only job one needs a ticket, for slot one.
private def chain : Input := ([[0]], [1, 1], [(0, 1)], 1)

example : Accept chain ([[0], [1]], [(1, 1)]) := by decide

-- A ticket for the wrong job cannot pay for the late slot.
example : ¬ Accept chain ([[0], [1]], [(0, 1)]) := by decide

-- A repeated arc is invalid even when the start times respect it.
example : ¬ Accept ([[0]], [1, 1], [(0, 1), (0, 1)], 1) ([[0], [1]], [(1, 1)]) := by decide

-- Closure checks the slot indices on the tickets themselves. Index one is missing.
example : ¬ Closed [0] [(0, 0), (0, 2)] := by decide

example : ¬ Accept ([[0]], [0], [], 3) ([[2]], [(0, 0), (0, 2)]) := by decide

example : Accept ([[0]], [0], [], 3) ([[2]], [(0, 0), (0, 1), (0, 2)]) := by decide

-- Distinct stages may not list the same set, even with different multiplicities.
example : ¬ stages [[0], [0, 0]] := by decide

-- Even on disjoint machines, consecutive stages must start in order.
example : ¬ Accept ([[0], [1]], [2], [], 0) ([[0, 0]], []) := by decide
example : Accept ([[0], [1]], [2], [], 0) ([[0, 1]], []) := by decide

-- A zero-job instance can have a stage that uses no machine.
example : Accept ([[]], [], [], 0) ([], []) := by decide

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardiness
