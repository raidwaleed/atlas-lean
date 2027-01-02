/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletionMemNP

/-!
# Tests for the single-server total completion time verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion

example : singleServerTwoMachinesEqualProcessingTotalCompletionDec ∈ Cslib.Complexity.NP :=
  singleServerTwoMachinesEqualProcessingTotalCompletion_mem_NP

example : verify ((1, [], 0), []) = true := by decide
example : verify ((0, [], 0), []) = false := by decide
example : verify ((2, [0], 2), [(false, 0)]) = true := by decide

-- Zipping must not silently drop a job or an extra certificate entry.
example : verify ((1, [0], 1), []) = false := by decide
example : verify ((1, [0], 1), [(false, 0), (true, 0)]) = false := by decide

-- An otherwise valid schedule exceeds the budget by one.
example : verify ((1, [2, 0], 4), [(false, 0), (true, 1)]) = false := by decide

-- Zero setup on the second machine inside the first setup consumes no server time.
example : verify ((1, [2, 0], 5), [(false, 0), (true, 1)]) = true := by decide

-- The same intervals cannot share a machine, even with zero setup on the second job.
example : verify ((1, [2, 0], 5), [(false, 0), (false, 1)]) = false := by decide

-- Overlapping nonempty setups cannot share the server.
example : verify ((1, [2, 1], 6), [(false, 0), (true, 1)]) = false := by decide

-- Only the machine and start are supplied: a forged running total cannot lower 3 + 2 to 4.
example :
    let rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool) := [(0, 2, 3, 0, 3, false), (1, 1, 2, 2, 4, true)]
    verify ((1, [2, 0], 4), rows.map fun (t, _, _, _, _, m) => (m, t)) = false := by decide

-- Identical entries still describe distinct jobs. Touching intervals are allowed.
example : verify ((1, [0, 0], 2), [(true, 0), (true, 0)]) = false := by decide
example : verify ((1, [0, 0], 3), [(true, 1), (true, 0)]) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion
