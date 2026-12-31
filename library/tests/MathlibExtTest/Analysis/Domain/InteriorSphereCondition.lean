/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Domain.InteriorSphereCondition

/-!
# Tests of the interior sphere condition

The open unit ball of `ℝ¹` satisfies the interior sphere condition at the boundary point `1`.
-/

namespace MathlibExtTest.Analysis.Domain.InteriorSphereCondition

open Metric WantedExt.Analysis.InteriorSphereConditionWanted
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted

private theorem single_mem_frontier :
    (EuclideanSpace.single 0 1 : Rn 1) ∈ frontier (ball (0 : Rn 1) 1) := by
  rw [frontier_ball _ one_ne_zero]
  simp

/-- The unit ball itself is an interior ball at its boundary point. -/
example : (InteriorSphereCondition 1 (ball 0 1) isOpen_ball _ single_mem_frontier).val :=
  ((InteriorSphereCondition 1 (ball 0 1) isOpen_ball _ single_mem_frontier).property).mpr
    ⟨0, 1, one_pos, subset_rfl, single_mem_frontier⟩

end MathlibExtTest.Analysis.Domain.InteriorSphereCondition
