/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionMemNP

/-!
# Tests of the flow-shop certificate
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion

example : mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  mpmFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP

-- A zero-weight predecessor still delays its successor. Both use machine 1 at the second stage.
private def chain : Shop := ([[0], [1, 0]], [0, 3], [(0, 1)], 12)
private def plan : Ticket := [(2, [(0, 0), (1, 1)]), (4, [(2, 0), (3, 1)])]

example : check (chain, plan) = true := by decide +kernel

-- The same schedule exceeds the bound 11.
example : check (([[0], [1, 0]], [0, 3], [(0, 1)], 11), plan) = false := by decide +kernel

-- A listed bound below the completion time cannot make a schedule cheaper.
example : check (chain, [(2, [(0, 0), (1, 1)]), (3, [(2, 0), (3, 1)])]) = false := by
  decide +kernel

-- Leaving a job out of the certificate does not skip the corresponding check.
example : check (chain, [(2, [(0, 0), (1, 1)])]) = false := by decide +kernel

-- A shared machine cannot serve two simultaneous operations, even at different stages.
example : check (([[0], [1, 0]], [0, 3], [], 12), [(2, [(0, 0), (1, 0)]), (3, [(1, 0), (2, 1)])]) =
    false := by decide +kernel

-- On the other machine the first job's second operation is no longer in the way.
example : check (([[0], [1, 0]], [0, 3], [], 12), [(2, [(0, 0), (1, 1)]), (3, [(1, 0), (2, 1)])]) =
    true := by decide +kernel

-- The arc makes the second job wait until the first is completed.
example : check (chain, [(2, [(0, 0), (1, 1)]), (3, [(1, 0), (2, 1)])]) = false := by
  decide +kernel

-- Machine sets are compared extensionally, even when there are no jobs.
example : check (([[1, 0], [0, 1, 1]], [], [], 0), []) = false := by decide +kernel

example : check (([[1]], [], [], 0), []) = true := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion
