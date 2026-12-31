/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespanMemNP

/-!
# Tests of the five-processor scheduling verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.FiveProcessorTaskSizeMakespanMemNP

open MetaMathlibExt.Complexity.NPComplete.FiveProcessorTaskSizeMakespan

-- Exact capacity, empty instance, and consecutive half-open intervals.
example : check ([(2, 3), (1, 2)], [], 5, 2) [0, 1] = true := by decide +kernel
example : check ([], [], 5, 0) [] = true := by decide +kernel
example : check ([(2, 5), (1, 5)], [], 5, 3) [0, 2] = true := by decide +kernel

-- Overload at a nonzero start, late completion, or a missing start time.
example : check ([(2, 3), (1, 3)], [], 5, 2) [0, 1] = false := by decide +kernel
example : check ([(2, 5), (1, 5)], [], 5, 2) [0, 2] = false := by decide +kernel
example : check ([(1, 1)], [], 5, 1) [] = false := by decide +kernel

-- A precedence constraint is rejected.
example : check ([(1, 1), (1, 1)], [(0, 1)], 5, 2) [0, 1] = false := by decide +kernel

example : fiveProcessorTaskSizeMakespanDec ∈ Cslib.Complexity.NP :=
  fiveProcessorTaskSizeMakespan_mem_NP

end CSLibExtTest.Complexity.NPComplete.FiveProcessorTaskSizeMakespanMemNP
