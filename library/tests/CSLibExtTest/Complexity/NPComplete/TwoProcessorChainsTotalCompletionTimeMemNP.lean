/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTimeMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime

example : twoProcessorChainsTotalCompletionTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorChainsTotalCompletionTime_mem_NP

-- Even for zero jobs the ledger must include its endpoint and the bound must be positive.
example : Accept ((2, [], 1, []), ([0], [], [], [0])) := by decide
example : ¬ Accept ((2, [], 0, []), ([0], [], [], [0])) := by decide

private abbrev jobs : Inst := (2, [(1, 1), (1, 1), (1, 1)], 4, [(0, 2)])

-- The last job starts just when the first two finish.
example : Accept (jobs, ([0, 1, 2, 3], [0, 0, 1], [1, 1, 2], [0, 1, 2, 4])) := by decide

-- Moving the last start back breaks both capacity and precedence.
example : let z : Input := (jobs, ([0, 1, 2, 3], [0, 0, 0], [1, 1, 1], [0, 1, 2, 3]))
    ¬ Capacity z ∧ ¬ Timing z := by decide

-- A missing intermediate index cannot hide an unchecked job, nor can a forged sum save time.
example : ¬ Ledger (jobs, ([0, 1, 3], [0, 0, 1], [1, 1, 2], [0, 1, 2, 4])) ∧
    ¬ Ledger (jobs, ([0, 1, 2, 3], [0, 0, 1], [1, 1, 2], [0, 1, 2, 3])) := by
  decide

-- A chain includes its transitive edge, which does not give a second immediate successor.
example : let c : Cert := ([0, 1, 2, 3], [], [], [])
    OrderCheck ((2, jobs.2.1, 6, [(0, 1), (1, 2), (0, 2)]), c) ∧
    ¬ OrderCheck ((2, jobs.2.1, 6, [(0, 1), (1, 2)]), c) ∧
    ¬ OrderCheck ((2, jobs.2.1, 6, [(0, 1), (0, 2)]), c) := by
  decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime
