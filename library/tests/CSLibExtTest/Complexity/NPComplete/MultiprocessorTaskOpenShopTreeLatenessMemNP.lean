/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLatenessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness

example : multiprocessorTaskOpenShopTreeLatenessDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopTreeLateness_mem_NP

-- With due date -1 and bound 2, a single job may finish at 1. The default start
-- time zero in the empty table is just as valid as an explicit zero.
example : check (1, [[0]], [([1], 0, 1)], [], 2, 0) ([], []) = true := by decide

-- A negative deadline truncated to zero still rules out a start at zero.
example : check (1, [[0]], [([1], 0, 1)], [], 0, 0) ([], []) = false := by decide

-- A redundant arc from 0 to 2 does not give 0 a second immediate successor.
private def chain : Input :=
  (1, [[0]], [([1], 2, 0), ([1], 3, 0), ([1], 4, 0)], [(0, 1), (1, 2), (0, 2)], 0, 1)

private def closureTable : Table := [[0, 1, 1], [0, 0, 1], [0, 0, 0]]

example : Tree chain closureTable := by decide

example : check chain ([[0], [1], [2]], closureTable) = true := by decide

-- A false reachability claim in the opposite direction fails the recurrence.
example : ¬ Closed chain [[0, 1, 1], [0, 0, 1], [1, 0, 0]] := by decide

-- The negative lateness bound moves every deadline back by one slot.
example : InTime chain [[0], [1], [2]] := by decide

example : ¬ InTime chain [[0], [1], [3]] := by decide

-- The verifier visits the middle job even if a proposed list of indices omits it.
example : ¬ Each chain.2.2.1 (fun j => j ∈ [0, 2, 3]) := by decide

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness
