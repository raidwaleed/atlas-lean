/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLatenessMemNP

/-! # Tests for the out-tree schedule certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness

example : multipurposeParallelOutTreeMaxLatenessDec ∈ Cslib.Complexity.NP :=
  multipurposeParallelOutTreeMaxLateness_mem_NP

private def jobs (arcs : List (ℕ × ℕ)) : Inst :=
  ((1, [[(1, [1])], [(1, [1])], [(1, [1])]], 0), arcs, [2, 3, 4], (0, 1))

-- Jobs 0, 1 and 2 start at times 0, 1 and 2 on machine 1. Job 0 has the descendants `desc`, and
-- job 1 has the descendant 2.
private def schedule (desc : List ℕ) : Cert :=
  ([(1, 0), (1, 1), (1, 2)], desc.map (Prod.mk 0) ++ [(1, 2)])

private instance (i w j k) : Decidable (covers i w j k) := by unfold covers; infer_instance
private instance (i w j) : Decidable (localTest i w j) := by unfold localTest; infer_instance
private instance (i w j k) : Decidable (pairTest i w j k) := by unfold pairTest; infer_instance
private instance (i w) : Decidable (valid i w) := by
  unfold valid MultiPurposeJobShopThreeJobs.MPMWellFormed; infer_instance

-- The shortcut into job 2 is not an extra immediate predecessor. All three jobs
-- finish exactly one unit early, as required by the negative lateness bound.
example : valid (jobs [(0, 1), (1, 2), (0, 2)]) (schedule [1, 2]) := by decide

-- Two incomparable parents really do violate the out-tree condition.
example : ¬ valid (jobs [(0, 2), (1, 2)]) (schedule [2]) := by decide

-- A table containing only the direct arcs misses a strict descendant.
example : ¬ valid (jobs [(0, 1), (1, 2)]) (schedule [1]) := by decide

-- A certificate cannot skip a job by omitting its row.
example : ¬ valid (jobs []) ([(1, 0), (1, 1)], []) := by decide

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelOutTreeMaxLateness
