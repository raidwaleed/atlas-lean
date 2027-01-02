/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasksMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks

open JobShopScheduling

example : threeProcessorJobShopTwoTasksDec ∈ Cslib.Complexity.NP :=
  threeProcessorJobShopTwoTasks_mem_NP

-- A task can start on a different processor just when its predecessor finishes.
example : check ((3, [[(2, 1), (1, 3)]], 3), [[0, 2]]) = true := by decide

-- Swapping the order violates job precedence, despite meeting the deadline.
example : check ((3, [[(2, 1), (1, 3)]], 3), [[1, 0]]) = false := by decide

-- A missing start time is read as `0`, here before the first task finishes.
example : check ((3, [[(2, 1), (1, 3)]], 3), [[0]]) = false := by decide

-- The last task must finish by the deadline.
example : check ((3, [[(2, 1), (1, 3)]], 2), [[0, 2]]) = false := by decide

-- Even two zero-length tasks must have distinct starts on a shared machine.
example : check ((3, [[(0, 1)], [(0, 1)]], 1), [[0], [0]]) = false := by decide

-- Two unit tasks on a shared machine need different time slots.
example : check ((3, [[(1, 2)], [(1, 2)]], 2), [[0], [0]]) = false := by decide
example : check ((3, [[(1, 2)], [(1, 2)]], 2), [[0], [1]]) = true := by decide

example : check ((3, [], 1), []) = true := by decide
example : check ((3, [[]], 1), [[]]) = false := by decide

-- The instance must have three processors, and consecutive tasks of a job must use different ones.
example : check ((2, [[(1, 1)]], 1), [[0]]) = false := by decide
example : check ((3, [[(1, 1), (1, 1)]], 2), [[0, 1]]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks
