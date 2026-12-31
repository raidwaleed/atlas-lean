/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingMemNP

namespace CSLibExtTest.Complexity.NPComplete.MinimaxApprovalVotingMemNP

open MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting

example : minimaxApprovalVotingDec ∈ Cslib.Complexity.NP := minimaxApprovalVoting_mem_NP

-- No votes: compare binary sizes without constructing a committee.
example : check (1024, [], 1024, 0) [] = true := by decide +kernel

example : check (3, [], 4, 1) [] = false := by decide +kernel

-- One empty ballot is different from no ballots.
example : check (0, [[]], 0, 0) [] = true := by decide +kernel

private abbrev votes : List (List Bool) := [[true, false], [true, false], [true, true]]

-- Two candidates, repeated votes and a tight radius.
example : check (2, votes, 1, 1) [true, false] = true := by decide +kernel

-- The last vote rules out radius zero; the opposite committee misses the first vote by two.
example : check (2, votes, 1, 0) [true, false] = false := by decide +kernel

example : check (2, votes, 1, 1) [false, true] = false := by decide +kernel

-- Neither ignoring the witness length nor ignoring the committee weight is sound.
example : check (2, votes, 1, 2) [true] = false := by decide +kernel

example : check (2, votes, 1, 2) [true, true] = false := by decide +kernel

example : check (2, [[true]], 1, 2) [true, false] = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.MinimaxApprovalVotingMemNP
