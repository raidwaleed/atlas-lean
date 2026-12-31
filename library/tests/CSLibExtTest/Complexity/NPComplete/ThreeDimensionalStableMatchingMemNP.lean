/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeDimensionalStableMatchingMemNP

/-! # Tests for three-dimensional stable matching in NP -/

namespace CSLibExtTest.Complexity.NPComplete.ThreeDimensionalStableMatchingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching

example : threeDimensionalStableMatchingDec ∈ Cslib.Complexity.NP :=
  threeDimensionalStableMatching_mem_NP

example : accepts (0, [], [], []) ([], []) := by
  simp [accepts, WellFormed, partnerOk]

private abbrev one : Instance := (1, [[(0, 0)]], [[(0, 0)]], [[(0, 0)]])

example : accepts one ([0], [0]) := by
  simp [accepts, WellFormed, isRanking_iff, partnerOk, blocks, Prefers]

-- An empty first table cannot hide an agent by making the index range empty.
example : ¬ accepts (1, [], [[(0, 0)]], [[(0, 0)]]) ([0], [0]) := by
  simp [accepts, WellFormed]

-- Omitting the only agent's partner fails the length check.
example : ¬ accepts one ([], [0]) := by
  simp [accepts, one, partnerOk]

example : bitDecode (α := Certificate) [true] = none := rfl

-- A duplicate pair fails even when the length and all the bounds are correct.
example : ¬ IsRanking 2 [(0, 0), (0, 1), (1, 0), (0, 0)] := by
  rw [isRanking_iff]
  decide

-- For the identity matching, (0,1,1) blocks: the respective improvements in rank are
-- from 2 to 1 for the first agent, and from 1 to 0 for the other two.
private abbrev ranking : Row := [(0, 1), (1, 1), (0, 0), (1, 0)]

example : blocks (2, [ranking, ranking], [ranking, ranking], [ranking, ranking])
    [0, 1] [0, 1] 0 1 1 := by
  unfold blocks Prefers
  decide

end CSLibExtTest.Complexity.NPComplete.ThreeDimensionalStableMatchingMemNP
