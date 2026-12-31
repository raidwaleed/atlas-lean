/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobsMemNP

/-! # Checks for the unit-time MPT open-shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs

example : multiprocessorTaskOpenShopReleaseLateJobsDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskOpenShopReleaseLateJobs_mem_NP

-- Both jobs are released at 2 and due at 3; their only operations need the same machine.
private abbrev simultaneous : Shop := (1, [[0]], [([1], 2, 3), ([1], 2, 3)], 1)

-- A job with a ticket below the budget need not provide usable slots.
example : accepts simultaneous ([0, 1], [[], [2]]) = true := by decide

-- The same ticket cannot justify postponing both jobs.
example : budget simultaneous ([0, 0], []) = false := by decide

-- Without postponement, simultaneous operations conflict.
example : compatible simultaneous ([1, 1], [[2], [2]]) = false := by decide

-- Both jobs are checked, even if the second slot is missing and defaults to zero.
example : accepts simultaneous ([1, 1], []) = false := by decide
example : timely simultaneous ([1, 1], [[2]]) = false := by decide

-- Machine sets must be distinct even when their lists differ in order and multiplicity.
example : shape (2, [[0, 1], [1, 0, 0]], [], 0) = false := by decide
example : shape (2, [[], [1, 0, 0]], [], 0) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs
