/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionMemNP

/-! # Tests of the sparse three-dimensional grid verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition

example : partialThreeDimensionalGridRecognitionDec ∈ Cslib.Complexity.NP :=
  partialThreeDimensionalGridRecognition_mem_NP

private def vertical (z : ℕ) : List Record :=
  [record 0 ![0, 0, 0], record 1 ![0, 0, z]]

-- Only the two endpoints need records, even with many isolated vertices.
example : check ((1024, [(0, 1)]), vertical 1) = true := by decide
example : check ((2, [(0, 1)]), vertical 2) = false := by decide
example : check ((2, [(0, 1)]), []) = false := by decide

-- Distinct labels cannot share a site, even when no edge joins them.
example : check ((2, []), vertical 0) = false := by decide
example : check ((0, []), []) = true := by decide

-- A valid placement cannot compensate for a malformed edge list.
example : check ((2, [(0, 1), (1, 0)]), vertical 1) = false := by decide
example : check ((2, [(0, 1), (0, 1)]), vertical 1) = false := by decide
example : check ((1, [(0, 1)]), vertical 1) = false := by decide
example : partialThreeDimensionalGridRecognitionDec [true] = false := by rfl

end MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition
