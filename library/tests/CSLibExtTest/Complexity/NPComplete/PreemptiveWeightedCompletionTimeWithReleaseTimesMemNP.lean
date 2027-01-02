/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesMemNP

/-!
# Deadline certificates for preemptive scheduling
-/

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes

-- The second job must use slot 1. The first can use slots 0 and 2, at total cost 7.
private def splitJob (k : ℕ) : Inst := ([(2, 0, 1), (1, 1, 2)], k)

#guard check (splitJob 7) [3, 2]
#guard !check (splitJob 6) [3, 2]
#guard !check (splitJob 7) [2, 2]
#guard !check (splitJob 7) [3]

-- Ample capacity overall, but two jobs compete for the same single slot after release.
#guard !check ([(1, 0, 1), (1, 5, 1), (1, 5, 1)], 20) [8, 6, 6]

-- Disconnected windows, a large binary processing time and the empty instance.
#guard check ([(1, 0, 1), (1, 7, 1)], 9) [1, 8]
#guard check ([(2 ^ 40, 0, 1)], 2 ^ 40) [2 ^ 40]
#guard check ([], 1) []

-- A deadline before the release, in an interval that the length test skips.
#guard !check ([(1, 3, 1)], 5) [1]

-- A zero length, a zero weight and a zero bound make the instance malformed.
#guard !check ([(0, 0, 1)], 5) [1]
#guard !check ([(1, 0, 0)], 5) [1]
#guard !check ([], 0) []

example : preemptiveWeightedCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP :=
  preemptiveWeightedCompletionTimeWithReleaseTimes_mem_NP

end MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes
