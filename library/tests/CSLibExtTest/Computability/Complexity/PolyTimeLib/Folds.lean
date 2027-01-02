/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolyTimeLib.Folds

/-!
# Tests for binary arithmetic as folds over bits

Small sums, differences and quotients, a borrow that is left over, and division by zero.
-/

namespace CSLibExtTest.Computability.Complexity.PolyTimeLib.Folds

open MetaMathlibExt.BitstringEncoding (bitEncode)
open Cslib.Complexity.PolyTimeLib

/-- `3 + 1 = 4`: the result bits come out with the latest one first, and no carry is left. -/
example : ([true, true, true].foldl addStep (([true, true], [true]), (false, []))).2 =
    (false, [true, false, false]) := by decide

/-- With fuel for two bits only, the carry is the highest bit of `4`. -/
example : ([true, true].foldl addStep (([true, true], [true]), (false, []))).2 =
    (true, [false, false]) := by decide

/-- `4 - 1 = 3`, and no borrow is left. -/
example : ([true, true, true].foldl subStep (([false, false, true], [true]), (false, []))).2 =
    (false, [false, true, true]) := by decide

/-- `1 - 2` leaves a borrow; on two bits the result is `3 = 1 - 2 + 4`. -/
example : ([true, true].foldl subStep (([true], [false, true]), (false, []))).2 =
    (true, [true, true]) := by decide

/-- `7 = 3 * 2 + 1`, reading the most significant bit first. -/
example : [true, true, true].foldl divStep (2, (0, 0)) = (2, (3, 1)) := by decide

/-- For the divisor `0` the loop subtracts nothing: every digit of the quotient is `1`, and the
remainder is the number itself. -/
example : [true, false].foldl divStep (0, (0, 0)) = (0, (3, 2)) := by decide

/-- The bound on the state holds for the divisor `0` too. -/
example : (bitEncode ([true, false].foldl divStep (0, (0, 0)))).length ≤
    12 * (bitEncode (((0, (0, 0)) : DivSt), [true, false])).length + 12 :=
  length_bitEncode_foldl_divStep_le (0, (0, 0)) [true, false] 2

end CSLibExtTest.Computability.Complexity.PolyTimeLib.Folds
