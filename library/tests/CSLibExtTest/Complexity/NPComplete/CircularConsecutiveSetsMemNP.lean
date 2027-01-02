/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CircularConsecutiveSetsMemNP

/-!
# Tests for the CIRCULAR CONSECUTIVE SETS verifier

Check the word search on decoded instances and exercise the decoding step on raw bit strings.
-/

namespace CSLibExtTest.Complexity.NPComplete.CircularConsecutiveSetsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets

-- The block `[2, 0]` occurs only across the join and reverses the input order.
example : verify ((3, [[0, 2]], 3), [0, 1, 2]) = true := by decide

-- An empty set needs no symbol, even over the empty alphabet.
example : verify ((0, [[]], 1), []) = true := by decide

-- The doubled word matches, but the input list repeats a symbol.
example : verify ((1, [[0, 0]], 1), [0]) = false := by decide

-- The first set matches, but no two consecutive positions contain both 0 and 2.
example : verify ((4, [[0, 1], [0, 2]], 4), [0, 1, 2, 3]) = false := by decide

-- A matching block does not excuse a zero bound, an overlong word or an out-of-alphabet symbol.
example : verify ((0, [[]], 0), []) = false := by decide
example : verify ((2, [[0]], 1), [0, 1]) = false := by decide
example : verify ((1, [[0]], 2), [0, 1]) = false := by decide

-- Use the same decoding of the instance and witness as `mem_NP_of_polyRaw`.
private def verifyBits (x y : List Bool) : Bool :=
  (bitDecode (delimit x ++ y)).elim false verify

-- The payload `[false]` decodes to `2` even though it is not the canonical encoding of `2`.
example : verifyBits (delimit (bitEncode (3 : ℕ)) ++
    (delimit (delimit (delimit [false])) ++ bitEncode (1 : ℕ)))
    (bitEncode ([2] : List ℕ)) = true := by decide

-- A truncated instance or an unfinished symbol frame fails to decode. An empty bit string
-- encodes the empty word, which works when the list of sets is empty and the bound is positive.
example : verifyBits [] (bitEncode ([] : List ℕ)) = false := by decide
example : verifyBits (bitEncode ((0, [], 1) : CircularConsecutiveSetsInstance)) [true] = false := by
  decide
example : verifyBits (bitEncode ((0, [], 1) : CircularConsecutiveSetsInstance)) [] = true := by
  decide

end CSLibExtTest.Complexity.NPComplete.CircularConsecutiveSetsMemNP
