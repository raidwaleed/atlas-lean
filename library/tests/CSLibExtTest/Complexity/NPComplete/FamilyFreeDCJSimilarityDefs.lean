/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FamilyFreeDCJSimilarityDefs
import Mathlib.Tactic.NormNum

/-! # Tests for the definitions of FAMILY-FREE DCJ SIMILARITY -/

namespace CSLibExtTest.Complexity.NPComplete.FamilyFreeDCJSimilarityDefs

open MetaMathlibExt.Complexity.NPComplete.FamilyFreeDCJSimilarity

-- A similarity entry `((0, 0), (1, 2))` gives `σ(0, 0) = 1 / 2`.
example : (similarityOfList 1 1 [((0, 0), (1, 2))]).sim 0 0 = 1 / 2 := by
  norm_num [similarityOfList]

-- A pair without an entry has similarity `0`.
example : (similarityOfList 1 2 [((0, 0), (1, 2))]).sim 0 1 = 0 := by
  norm_num [similarityOfList]

-- The value of an entry is capped at `1`.
example : (similarityOfList 1 1 [((0, 0), (3, 2))]).sim 0 0 = 1 := by
  norm_num [similarityOfList]

-- The threshold `(3, 4)` is `3 / 4`.
example : threshold ([true], [true], [], [], [], 3, 4) = 3 / 4 := by
  norm_num [threshold]

end CSLibExtTest.Complexity.NPComplete.FamilyFreeDCJSimilarityDefs
