/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion

example : singleMachineUnitChainsUnitLagWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  singleMachineUnitChainsUnitLagWeightedCompletion_mem_NP

-- The first job has zero weight but still forces a gap before the second one.
example : check (([0, 5], [[0, 1]], 1, 15), [0, 2]) = true := by decide

-- Within the budget, consecutive starts are still not legal.
example : check (([0, 5], [[0, 1]], 1, 15), [0, 1]) = false := by decide

-- Neither leaving out the expensive job's start nor lowering the budget works.
example : check (([0, 5], [], 1, 0), [0]) = false := by decide

example : check (([0, 5], [], 1, 0), [0, 2]) = false := by decide

example : check (([0, 5], [], 1, 14), [0, 2]) = false := by decide

example : check (([], [[]], 1, 0), []) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion
