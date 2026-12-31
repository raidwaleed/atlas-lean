/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumSumOfSquaresMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares

example : minimumSumOfSquaresDec ∈ Cslib.Complexity.NP := minimumSumOfSquares_mem_NP

-- Three parts, with an empty middle part, and a tight budget.
example : MinimumSumOfSquaresFeasible ([1, 2, 4], 3, 25) :=
  (sound (w := [0, 0, 2]) (by decide)).2

example : ¬ Valid ([1, 2, 4], 3, 24) [0, 0, 2] := by decide

-- The labels `0, 1` meet the budget exactly. An out-of-range label and a missing label are
-- rejected, together and separately.
example : Valid ([3, 1], 2, 10) [0, 1] ∧ ∀ w ∈ [[2], [0, 2], [0]], ¬ Valid ([3, 1], 2, 10) w := by
  decide

-- The only possible square exceeds the budget (9 > 8). The empty certificate is rejected too.
example : ¬ Valid ([3], 1, 8) [0] ∧ ¬ Valid ([3], 1, 8) [] := by decide

-- A part count above the number of items is rejected, whatever the certificate.
example (w : List ℕ) : ¬ Valid ([1], 2, 1) w := fun h => absurd h.1 (by decide)

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfSquares
