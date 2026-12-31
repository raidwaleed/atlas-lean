/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsMemNP

/-!
# Three-job MPT flow-shop certificate tests

Stage `0` needs machine `0` and stage `1` needs machines `0` and `1`, so every two operations of
positive length conflict. The jobs have processing times `(1, 1)`, `(1, 0)` and `(0, 1)`, and the
bound is `4`. The tests evaluate the verifier's decoded check `check` on tables of start times.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs

open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance)

private abbrev example₀ : MultipurposeFlowShopThreeJobsInstance :=
  (2, [[0], [0, 1]], [[1, 1], [1, 0], [0, 1]], 4)

-- The operations run in `[0, 1)`, `[1, 2)`, `[2, 3)` and `[3, 4)`; the zero-length operations
-- occupy no machine time.
private theorem check_schedule : check (example₀, [[0, 1], [2, 3], [0, 3]]) = true := by
  decide

-- The certificate yields a well-formed instance and a schedule meeting the bound.
example : WellFormed example₀ ∧ MultiprocessorTaskFlowShopThreeJobsFeasible example₀ :=
  sound _ _ check_schedule

-- Entries and rows beyond the stages and jobs are ignored.
example : check (example₀, [[0, 1, 9], [2, 3], [0, 3], [7]]) = true := by
  decide

-- The last operation of job two would end at `5 > 4`.
example : check (example₀, [[0, 1], [2, 3], [0, 4]]) = false := by
  decide

-- Job one would run on machine `0` in `[1, 2)`, together with the second operation of job zero.
example : check (example₀, [[0, 1], [1, 3], [0, 3]]) = false := by
  decide

-- The missing start time of the second operation of job one reads as zero, before the first ends.
example : check (example₀, [[0, 1], [2], [0, 3]]) = false := by
  decide

-- Two stages with the same machine set, listed in different orders, are not allowed.
example : check ((2, [[0, 1], [1, 0]], [[1, 1], [1, 0], [0, 1]], 4), [[0, 1], [2, 3], [0, 3]]) =
    false := by
  decide

-- An input that decodes to no instance is a no-instance.
example : multiprocessorTaskFlowShopThreeJobsDec [true] = false :=
  rfl

example : multiprocessorTaskFlowShopThreeJobsDec ∈ Cslib.Complexity.NP :=
  multiprocessorTaskFlowShopThreeJobs_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs
