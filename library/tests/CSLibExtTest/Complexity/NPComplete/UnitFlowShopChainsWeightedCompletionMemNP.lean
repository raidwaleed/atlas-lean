/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionMemNP

/-!
# Tests for the weighted unit flow shop verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion

example : unitFlowShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  unitFlowShopChainsWeightedCompletion_mem_NP

example : check (([], [], 0), []) = true := by decide

-- Costs are 2 * 2 and 3 * 4. The second job starts just as the first finishes.
example : check (([2, 3], [(0, 1)], 16), [0, 2]) = true := by decide
example : check (([2, 3], [(0, 1)], 15), [0, 2]) = false := by decide
example : check (([2, 3], [(1, 0)], 16), [0, 2]) = false := by decide
example : check (([2, 3], [(0, 2)], 16), [0, 2]) = false := by decide
example : check (([2, 3], [], 15), [0, 2]) = false := by decide

-- An arc keeps its second job waiting until both operations of the first are done.
example : check (([2, 3], [(0, 1)], 16), [0, 1]) = false := by decide
example : check (([2, 3], [], 16), [0, 1]) = true := by decide

-- Zero-weight jobs still need distinct slots, and every job needs a start time.
example : check (([0, 0], [], 0), [0, 1]) = true := by decide
example : check (([0, 0], [], 0), [0, 0]) = false := by decide
example : check (([0, 0], [], 0), [0]) = false := by decide

-- A job has at most one immediate successor and at most one immediate predecessor.
example : check (([0, 0, 0], [(0, 1), (1, 2)], 0), [0, 2, 4]) = true := by decide
example : check (([0, 0, 0], [(0, 1), (0, 2)], 0), [0, 2, 4]) = false := by decide
example : check (([0, 0, 0], [(0, 2), (1, 2)], 0), [0, 2, 4]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion
