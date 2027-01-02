/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopMemNP

/-! # Tests of the three-processor unit-time job-shop verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop

example : threeProcessorUnitJobShopDec ∈ Cslib.Complexity.NP := threeProcessorUnitJobShop_mem_NP

-- Two jobs may use different processors simultaneously and exchange them at the next tick.
example : check ((3, [[(1, 1), (1, 2)], [(1, 2), (1, 1)]], 2), [[0, 1], [0, 1]]) = true := by
  decide

-- Two tasks on one processor may run one after the other, but not at the same time.
example : check ((3, [[(1, 1)], [(1, 1)]], 2), [[0], [0]]) = false := by decide
example : check ((3, [[(1, 1)], [(1, 1)]], 2), [[0], [1]]) = true := by decide

-- Neither a simultaneous start within a job nor a start at the deadline works.
example : check ((3, [[(1, 1), (1, 2)]], 2), [[0, 0]]) = false := by decide
example : check ((3, [[(1, 1)]], 2), [[2]]) = false := by decide
example : check ((3, [[(1, 1)]], 2), [[1]]) = true := by decide

-- A start time that the certificate leaves out counts as `0`.
example : check ((3, [[(1, 1)], [(1, 1)]], 2), []) = false := by decide
example : check ((3, [[(1, 1)], [(1, 2)]], 2), []) = true := by decide

-- Empty collections of jobs are allowed, but empty jobs are not.
example : check ((3, [], 1), []) = true := by decide
example : check ((3, [[]], 1), [[]]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitJobShop
