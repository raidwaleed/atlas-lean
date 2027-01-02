/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion

example : o2UnitChainsNoWaitWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  o2UnitChainsNoWaitWeightedCompletion_mem_NP

-- Two jobs of weights `3` and `5` with the arc `(0, 1)`, cost bound `K` and start times `c`.
private abbrev CheckTwo (K : ℕ) (c : List ℕ × List ℕ) : Prop := Check ([3, 5], [(0, 1)], K) c

-- The second job runs in the opposite order after the first one finishes.
-- The two costs are 3 * 2 and 5 * 4.
example : CheckTwo 26 ([0, 3], [1, 2]) := by decide

-- The bound must cover both products in full.
example : ¬ CheckTwo 25 ([0, 3], [1, 2]) := by decide

-- A missing start time reads as `0`, which here repeats the start time of the first job.
example : ¬ CheckTwo 26 ([0], [1, 2]) := by decide

-- Start times that go against the arc fail even when their cost is within the bound.
example : ¬ CheckTwo 26 ([3, 0], [2, 1]) := by decide

-- A gap between the operations fails the no-wait check, even for zero weight.
example : ¬ Check ([0], [], 0) ([0], [2]) := by decide

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion
