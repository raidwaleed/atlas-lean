/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThreeMemNP

/-!
# Tests for the deadline-three scheduling verifier

Exercise the start-time list, the capacity check and the distinction between an increasing
edge list and a strict partial order.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance)
open MetaMathlibExt.BitstringEncoding

example : precedenceConstrainedSchedulingDeadlineThreeDec ∈ Cslib.Complexity.NP :=
  precedenceConstrainedSchedulingDeadlineThree_mem_NP

-- Three successive tasks fill all three slots on one processor.
example : check ([1, 1, 1], 1, [(0, 1), (1, 2), (0, 2)], 3) [0, 1, 2] = true := by decide

-- The order is missing its transitive edge, despite the increasing start times.
example : check ([1, 1, 1], 1, [(0, 1), (1, 2)], 3) [0, 1, 2] = false := by decide

-- Equal start times collide on one processor, even with different encodings of two.
example : check ([1, 1], 1, [], 3) [2, 2] = false := by decide
example : check ([1, 1], 1, [], 3) [0, 0] = false := by decide
example : check ([1, 1], 1, [], 3)
    [Computability.decodeNat [false], Computability.decodeNat [false, true]] = false := by decide

-- A large processor count needs no unary expansion, including for the empty schedule.
example : check ([1, 1], 1024, [], 3) [0, 0] = true := by decide
example : check ([], 1, [], 3) [] = true := by decide
example : check ([1], 1, [(0, 1)], 3) [0] = false := by decide
example : check ([1], 1, [], 2) [0] = false := by decide
example : check ([1], 1, [], 3) [3] = false := by decide
example : check ([1], 1, [], 3) [] = false := by decide
example : (bitDecode (α := PrecedenceConstrainedSchedulingInstance × List ℕ)
    (delimit [true] ++ [false])).elim false (fun z => check z.1 z.2) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDeadlineThree
