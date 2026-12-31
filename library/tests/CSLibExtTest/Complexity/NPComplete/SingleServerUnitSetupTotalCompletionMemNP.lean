/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionMemNP

/-!
# Tests for the single-server total completion verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion

example : singleServerUnitSetupTotalCompletionDec ∈ Cslib.Complexity.NP :=
  singleServerUnitSetupTotalCompletion_mem_NP

-- A zero-duration job still occupies its machine for one unit. The second job can start
-- exactly when the first finishes. The completion times are 1 and 3.
private def backToBack : List (ℕ × ℕ) := [(0, 0), (0, 1)]

example : check (1, [0, 1], 4) backToBack = true := by decide

example : check (1, [0, 1], 3) backToBack = false := by decide

-- Equal setup times on different machines still require the same server.
example : check (2, [0, 0], 2) [(0, 0), (1, 0)] = false := by decide

-- Distinct setup times, but the first job is still processing on the same machine.
example : check (1, [2, 0], 5) [(0, 0), (0, 1)] = false := by decide

-- On another machine the second job need not wait for the first one.
example : check (2, [2, 0], 5) [(0, 0), (1, 1)] = true := by decide

-- Machine 1 does not exist when there is only one machine.
example : check (1, [0], 1) [(1, 0)] = false := by decide

-- Every job needs an entry.
example : check (1, [0, 1], 4) [(0, 0)] = false := by decide

example : check (1, [], 0) [] = true := by decide
example : check (0, [], 0) [] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion
