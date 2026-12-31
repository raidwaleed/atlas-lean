/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionMemNP

/-!
# Tests of the weighted unit open-shop verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletion
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance)

example : unitOpenShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  unitOpenShopChainsWeightedCompletion_mem_NP

private def accepts (i : TwoProcessorUnitFlowShopChainsTardinessInstance)
    (s : List (ℕ × ℕ)) := check (i, s)

example : accepts ([], [], 0) [] = true := by decide

-- Opposite machine orders, with the same completion time for both jobs.
example : accepts ([3, 2], [], 10) [(0, 1), (1, 0)] = true := by decide
example : accepts ([3, 2], [], 9) [(0, 1), (1, 0)] = false := by decide

-- A job without listed start times starts both operations at `0`.
example : accepts ([3, 2], [], 10) [(0, 1)] = false := by decide

-- Repeating the same arc preserves the relation. Sharing only a tail or only a head does not form
-- chains.
example : accepts ([0, 1], [(0, 1), (0, 1)], 4) [(1, 0), (2, 3)] = true := by decide
example : accepts ([0, 0, 0], [(0, 1), (0, 2)], 0) [(0, 1), (2, 3), (3, 2)] = false := by decide
example : accepts ([0, 0, 0], [(0, 2), (1, 2)], 0) [(0, 1), (1, 0), (2, 3)] = false := by decide

-- An arc naming a missing job.
example : accepts ([0], [(0, 1)], 0) [(0, 1), (2, 3)] = false := by decide

-- A precedence violation, a machine collision and concurrent operations of one job.
example : accepts ([0, 0], [(0, 1)], 0) [(0, 1), (1, 0)] = false := by decide
example : accepts ([0, 0], [], 0) [(0, 1), (0, 2)] = false := by decide
example : accepts ([0], [], 0) [(0, 0)] = false := by decide

-- Noncanonical binary weight two, followed by empty arcs and bound four.
example : (bitDecode (delimit (delimit [false]) ++ (delimit [] ++ bitEncode (4 : ℕ)))).map
    (accepts · [(0, 1)]) = some true := by decide
example : (bitDecode [true]).map (accepts · []) = none := by decide

end CSLibExtTest.Complexity.NPComplete.UnitOpenShopChainsWeightedCompletionMemNP
