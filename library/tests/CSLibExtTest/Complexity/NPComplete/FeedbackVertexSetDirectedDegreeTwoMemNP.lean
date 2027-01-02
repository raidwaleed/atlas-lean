/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoMemNP

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo

example : feedbackVertexSetDirectedDegreeTwoDec ∈ Cslib.Complexity.NP :=
  feedbackVertexSetDirectedDegreeTwo_mem_NP

-- Only the tail needs a rank, even with many isolated vertices.
example : Check (2 ^ 40, [(0, 1)], 1) ([], [(0, 0)]) := by decide

-- Deleting one tail breaks a two-cycle. Without deletion even conflicting ranks fail.
private abbrev cycle : FeedbackVertexSetDirectedInstance := (2, [(0, 1), (1, 0)], 1)

example : Check cycle ([0], [(1, 0)]) := by decide

example : ¬ Check cycle ([], [(0, 0), (1, 1), (0, 2)]) := by decide

-- A third outgoing arc fails independently of the proposed deletion.
private abbrev fork : FeedbackVertexSetDirectedInstance := (4, [(0, 1), (0, 2), (0, 3)], 1)

example : ¬ Check fork ([0], []) := by decide

-- One arc is accepted with its tail deleted, but listing it twice is not.
example : Check (3, [(2, 0)], 1) ([2], []) := by decide

example : ¬ Check (3, [(2, 0), (2, 0)], 1) ([2], []) := by decide

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwo
