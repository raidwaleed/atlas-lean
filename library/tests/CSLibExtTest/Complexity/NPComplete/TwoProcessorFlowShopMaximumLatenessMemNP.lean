/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLatenessMemNP

/-! # Tests for the two-processor flow-shop maximum lateness verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness

example : twoProcessorFlowShopMaximumLatenessDec ∈ Cslib.Complexity.NP :=
  twoProcessorFlowShopMaximumLateness_mem_NP

-- Two identical jobs, each due at time 4, with lateness at most -1.
private def jobs : TwoProcessorFlowShopMaximumLatenessInstance :=
  ([(1, 1, 4), (1, 1, 4)], (0, 1))

-- The second job starts each operation exactly when the first one ends.
example : check (jobs, [(0, 1), (1, 2)]) = true := by decide

-- Identical jobs cannot share their time slots, on both machines or on one of them.
example : check (jobs, [(0, 1), (0, 1)]) = false := by decide
example : check (jobs, [(0, 1), (0, 2)]) = false := by decide
example : check (jobs, [(0, 2), (1, 2)]) = false := by decide

-- One pair is missing, or one is left over.
example : check (jobs, [(0, 1)]) = false := by decide
example : check (jobs, [(0, 1), (1, 2), (2, 3)]) = false := by decide

-- The second job ends at its due date, which is too late for the negative offset.
example : check (jobs, [(0, 1), (1, 3)]) = false := by decide

-- The second job starts on the second machine before it is completed on the first one.
example : check (jobs, [(0, 1), (2, 2)]) = false := by decide

-- No jobs, arbitrary negative bound, and an empty certificate.
example : check (([], (0, 7)), []) = true := by decide

-- The second operation takes no time.
example : check (([(2, 0, 2)], (0, 0)), [(0, 2)]) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness
