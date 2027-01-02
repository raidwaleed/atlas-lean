/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryIndex

/-! # Tests for unary-index loops and ordered pair lookup -/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

-- Tags can select blocks of different lengths, including the empty encoding of zero.
example : IsPolyTime fun x => ((List.range (afterFrame x).length).product [true, false]).flatMap
    fun p => if p.2 then bitEncode p.1 else x := by
  apply polyFlatMapRangeProduct [true, false] polyAfterFrame (fun x p =>
    if p.2 then bitEncode p.1 else x)
  intro t
  cases t
  · exact polyFirstFrame
  · exact (PolyCount.length polyAfterFrame).binary

example : containsPair (bitEncode ([(0, 1), (0, 1)] : List (ℕ × ℕ))) 0 1 = true := by
  rw [containsPair_iff]
  simp

example : containsPair (bitEncode ([(0, 1)] : List (ℕ × ℕ))) 1 0 = false := by
  rw [Bool.eq_false_iff, Ne, containsPair_iff]
  simp

example : containsPair (bitEncode ([] : List (ℕ × ℕ))) 0 0 = false := by
  rw [Bool.eq_false_iff, Ne, containsPair_iff]
  simp

end Cslib.Complexity.PolynomialEncoding.FrameLoop
