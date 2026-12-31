/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CoveringPointsByLinesMemNP

/-! # Tests of the covering-points verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines

open MetaMathlibExt.BitstringEncoding

example : coveringPointsByLinesDec ∈ Cslib.Complexity.NP := coveringPointsByLines_mem_NP

private abbrev a : Pt := ((0, 1), (0, 0))
private abbrev b : Pt := ((0, 1), (2, 0))
private abbrev d : Pt := ((0, 0), (1, 0))

-- Vertical line with negative abscissa, and a singleton off that line.
example : check (([a, b, ((0, 1), (1, 0)), d], 2), [(a, b), (d, d)]) = true := by decide

-- A vanishing determinant for equal endpoints does not certify the whole plane.
example : check (([a, b], 1), [(a, a)]) = false := by decide

-- Repeated points compare equal despite different signed representations.
example : check (([a, ((1, 2), (1, 1))], 1), [(a, b)]) = false := by decide

-- A cover exceeding the budget is not a certificate.
example : check (([a, b], 1), [(a, a), (b, b)]) = false := by decide

-- Decode the paired words as in the shared verifier.
private def checkEncoded (x w : List Bool) : Bool :=
  (bitDecode (delimit x ++ w)).elim false check

-- Noncanonical budget two, empty point set and empty certificate.
example : checkEncoded (delimit [] ++ [false]) [] = true := by decide

example : checkEncoded (delimit []) [] = false := by decide
example : checkEncoded [true] [] = false := by decide
example : checkEncoded (delimit [] ++ [true]) [true] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines
