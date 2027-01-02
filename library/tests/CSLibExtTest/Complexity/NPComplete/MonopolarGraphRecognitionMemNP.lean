/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MonopolarGraphRecognitionMemNP

/-!
# Tests of the monopolar graph verifier

The two edges of the path point away from the middle vertex in the input. The other vertices
are isolated.
-/

namespace CSLibExtTest.Complexity.NPComplete.MonopolarGraphRecognitionMemNP

open MetaMathlibExt.Complexity.NPComplete.MonopolarGraphRecognition

private def path : MonopolarGraphRecognitionInstance := (1000, [(1, 0), (1, 2)])

-- The cluster part cannot contain the whole path.
example : verify (path, []) = false := by decide

-- Either the middle vertex or the two leaves can form the independent part.
example : verify (path, [1]) = true := by decide
example : verify (path, [0, 2]) = true := by decide
example : verify (path, [0, 1]) = false := by decide

-- Closing the triangle allows an empty independent part.
example : verify ((3, [(1, 0), (1, 2), (2, 0)]), []) = true := by decide

-- Reject duplicate edges in either orientation, loops and out-of-range endpoints.
example : verify ((2, [(0, 1), (1, 0)]), []) = false := by decide
example : verify ((2, [(0, 1), (0, 1)]), []) = false := by decide
example : verify ((2, [(1, 1)]), []) = false := by decide
example : verify ((2, [(0, 2)]), []) = false := by decide

-- The decision problem rejects an undecodable input.
example : monopolarGraphRecognitionDec [] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.MonopolarGraphRecognitionMemNP
