/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoundedDiameterAugmentationMemNP

/-! # Tests for the bounded-diameter augmentation verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode delimit)

example : boundedDiameterAugmentationDec ∈ Cslib.Complexity.NP :=
  boundedDiameterAugmentation_mem_NP

-- Two isolated vertices require exactly one edge. Its orientation is immaterial.
private def isolated : BoundedDiameterAugmentationInstance := ([true, true], [], 1, 1)

private def levels : List Level := [(0, 0, 0), (0, 1, 1), (1, 1, 0), (1, 0, 1)]

private def witness : Certificate := ([(1, 0)], levels)

example : check isolated witness = true := by decide

-- The correct records do not justify themselves without the added edge.
example : check isolated ([], levels) = false := by decide

-- Even repeated edges consume space in the proposed list.
example : check isolated ([(1, 0), (0, 1)], levels) = false := by decide

-- Vertex 1 must be covered even if the records mention only vertex 0.
example : check isolated ([(1, 0)], [(0, 0, 0)]) = false := by decide

-- Missing pair, non-decreasing parent and level beyond the diameter bound.
example : check isolated ([(1, 0)], levels.take 3) = false := by decide

example : check isolated ([(1, 0)], (0, 0, 1) :: levels) = false := by decide

example : check isolated ([(1, 0)], (2, 0, 1) :: levels) = false := by decide

-- The original edge list must describe a simple graph on the given vertices.
example : check ([true, true], [(0, 1)], 1, 1) ([], levels) = true := by decide
example : check ([true, true], [(0, 1), (0, 1)], 1, 1) witness = false := by decide
example : check ([true, true], [(0, 1), (1, 0)], 1, 1) witness = false := by decide
example : check ([true, true], [(0, 0)], 1, 1) witness = false := by decide
example : check ([true, true], [(0, 2)], 1, 1) witness = false := by decide

-- A truncated certificate or instance fails decoding.
example : bitDecode (α := BoundedDiameterAugmentationInstance × Certificate)
    (delimit (bitEncode isolated) ++ [true]) = none := by decide
example : bitDecode (α := BoundedDiameterAugmentationInstance × Certificate)
    (delimit [true] ++ bitEncode witness) = none := by decide

end MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation
