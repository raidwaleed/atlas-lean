/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs

open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling

example : threeProcessorJobShopThreeJobsDec ∈ Cslib.Complexity.NP :=
  threeProcessorJobShopThreeJobs_mem_NP

private def input : JobShopSchedulingInstance :=
  (3, [[(0, 1), (1, 2)], [(1, 1)], [(1, 3)]], 2)

-- The first task takes no time. Its successor may start immediately on another processor.
example : check (input, [[0, 0], [1], [0]]) = true := by decide +kernel

-- The zero-duration task still reserves its start time on processor 1.
example : check (input, [[0, 0], [0], [0]]) = false := by decide +kernel

-- All three first tasks are present but job 0 is missing its successor.
example : check (input, [[0], [1], [0]]) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs
