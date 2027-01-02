/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AllKSimplicialRecognitionMemNP

/-!
# Tests for the sparse neighbourhood verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition

example : allKSimplicialRecognitionDec 3 ∈ Cslib.Complexity.NP :=
  allKSimplicialRecognition_mem_NP 3

-- No record is needed for an isolated vertex, even with a large binary vertex count.
example : verify 3 ((2 ^ 40, []), []) = true := by decide

-- The two incidences centred at 1 use opposite fields of their respective records.
example : verify 3 ((3, [(0, 1), (1, 2)]), [(0, 1), (0, 0)]) = true := by decide

example : verify 3 ((3, [(0, 1), (1, 2)]), [(1, 0), (0, 1)]) = false := by decide

-- A closing edge allows the neighbours to share a label.
example : verify 3 ((3, [(0, 1), (1, 2), (2, 0)]), [(0, 0), (0, 0), (0, 0)]) = true := by decide

example : verify 3 ((2, [(0, 1)]), [(3, 0)]) = false := by decide

-- Duplicate edges in either orientation, loops and out-of-range endpoints are malformed.
example : verify 3 ((2, [(0, 1), (1, 0)]), [(0, 0), (0, 0)]) = false := by decide
example : verify 3 ((2, [(0, 1), (0, 1)]), [(0, 0), (0, 0)]) = false := by decide
example : verify 3 ((2, [(0, 0)]), [(0, 0)]) = false := by decide
example : verify 3 ((2, [(0, 2)]), [(0, 0)]) = false := by decide

-- A short certificate must not hide the last edge from the check.
example : verify 3 ((2, [(0, 1)]), []) = false := by decide

example : allKSimplicialRecognitionDec 3 [true] = false := by rfl

end MetaMathlibExt.Complexity.NPComplete.AllKSimplicialRecognition
