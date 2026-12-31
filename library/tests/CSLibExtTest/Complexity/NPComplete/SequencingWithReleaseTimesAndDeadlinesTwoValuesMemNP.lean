/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesMemNP

/-! # Start-time tests for sequencing with two release times and two deadlines -/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues

open ReleaseDeadlinesScheduling

example : sequencingWithReleaseTimesAndDeadlinesTwoValuesDec ∈ Cslib.Complexity.NP :=
  sequencingWithReleaseTimesAndDeadlinesTwoValues_mem_NP

example : verify ([], []) = true := by decide
example : sequencingWithReleaseTimesAndDeadlinesTwoValuesDec [true] = false := by rfl

private def twins : ReleaseDeadlinesSchedulingInstance := [(1, 0, 2), (1, 0, 2)]

-- Jobs need not occur in chronological order. Touching endpoints are allowed.
example : verify (twins, [1, 0]) = true := by decide

-- Identical jobs still need separate, non-overlapping intervals.
example : verify (twins, [0, 0]) = false := by decide
example : verify (twins, [0]) = false := by decide
example : verify (twins, [1, 1]) = false := by decide
example : verify ([(2, 0, 4), (2, 0, 4)], [0, 1]) = false := by decide

-- Starting before release or finishing after the deadline is not allowed.
example : verify ([(1, 1, 2)], [0]) = false := by decide
example : verify ([(1, 1, 2)], [2]) = false := by decide

-- Zero processing time is disallowed even when the job fits in its window.
example : verify ([(0, 0, 1)], [0]) = false := by decide

-- Two distinct release times and deadlines are allowed, but not three of either.
example : verify ([(1, 0, 1), (2, 1, 3)], [0, 1]) = true := by decide
example : verify ([(1, 0, 3), (1, 1, 3), (1, 2, 3)], [0, 1, 2]) = false := by decide
example : verify ([(1, 0, 1), (1, 0, 2), (1, 0, 3)], [0, 1, 2]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues
