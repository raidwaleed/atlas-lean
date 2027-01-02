/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoDirRecognitionMemNP

/-! # Checks for the 2-DIR recognition verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition

open BitstringEncoding

example : twoDirRecognitionDec ∈ Cslib.Complexity.NP := twoDirRecognition_mem_NP

-- The representation uses signed differences, not truncated subtraction of naturals.
example : toPoint ((1, 3), (5, 2)) = ((-2 : ℝ), (3 : ℝ)) := by
  norm_num [toPoint, Prod.map, GeometricTravelingSalesman.point, GeometricTravelingSalesman.toInt]

example (s : Seg) : segPoints s = SimpleGraph.Segment (toPoint s.1) (toPoint s.2) := rfl

private def edge : TwoDirRecognitionInstance := (2, [(0, 1)])
private def left : ℕ × Box ℕ := (0, ((0, 1), (0, 0)))
private def corner : Cert := [left, (1, ((1, 1), (0, 1)))]

-- Closed segments can meet at a shared endpoint, overlap or coincide.
example : Check edge corner := by decide
example : Check (2, [(1, 0)]) [left, (1, ((0, 2), (0, 0)))] := by decide
example : Check edge [left, (1, ((0, 1), (0, 0)))] := by decide

-- The same contact must be rejected on a nonedge, and a listed edge cannot be missed.
example : ¬ Check (2, []) corner := by decide
example : ¬ Check edge [left, (1, ((0, 1), (1, 1)))] := by decide
example : ¬ Check edge [left] := by decide

-- A point and a box of positive area both fail the axis segment test.
example : ¬ Check edge [left, (1, ((0, 0), (0, 0)))] := by decide
example : ¬ Check edge [left, (1, ((0, 1), (0, 1)))] := by decide

-- Isolated vertices need no records, even with a large binary vertex count.
example : Check (0, []) [] := by decide
example : Check (65536, [(0, 1)]) corner := by decide

-- The payload [false] decodes to two, as the canonical encoding [false, true] does, so the check
-- sees the decoded numbers both for matching and for detecting duplicates.
private def rawEdge := delimit (delimit [false] ++ [true])
private def upper : Cert := [(2, ((0, 1), (0, 0))), (1, ((1, 1), (0, 1)))]

example : bitDecode (delimit [true, true] ++ rawEdge) =
    some ((3, [(2, 1)]) : TwoDirRecognitionInstance) := by decide
example : bitDecode (bitEncode ((3, [(2, 1)]) : TwoDirRecognitionInstance) ++ rawEdge) =
    some ((3, [(2, 1), (2, 1)]) : TwoDirRecognitionInstance) := by decide
example : Check (3, [(2, 1)]) upper := by decide
example : ¬ Check (3, [(2, 1), (2, 1)]) upper := by decide

-- Malformed graphs.
example : ¬ Check (2, [(0, 1), (1, 0)]) corner := by decide
example : ¬ Check (2, [(0, 1), (0, 1)]) corner := by decide
example : ¬ Check (1, [(0, 1)]) corner := by decide
example : ¬ Check (1, [(0, 0)]) [left] := by decide

-- A truncated input and a truncated certificate fail to decode, and the input is rejected.
example : twoDirRecognitionDec [true] = false := by
  simp [twoDirRecognitionDec, show bitDecode (α := TwoDirRecognitionInstance) [true] = none from rfl]
example : bitDecode (α := Cert) [true] = none := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition
