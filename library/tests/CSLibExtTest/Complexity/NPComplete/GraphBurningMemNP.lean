/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.GraphBurningMemNP

/-!
# GRAPH BURNING verifier tests

The checks use burn times for the endpoints of the edges only. They include an edge along which the
fire spreads and isolated vertices with their own implicit ignitions. They also probe invalid times
and counts.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphBurningMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphBurning

example : graphBurningDec ∈ Cslib.Complexity.NP := graphBurning_mem_NP

-- The first ignition spreads across the edge. The second round is free for vertex 2.
example : Check (3, [(1, 0)], 2) [1, 0] := by
  decide

-- No recorded time is needed for exponentially many isolated vertices.
example : Check (2 ^ 60, [], 2 ^ 60) [] := by
  decide

-- With only two rounds for three isolated vertices, the ignitions exceed the budget.
example : ¬Check (3, [], 2) [] := by
  decide

-- Two isolated vertices besides an edge need three ignitions.
example : ¬Check (4, [(0, 1)], 2) [0, 1] := by
  decide

-- Two distinct vertices cannot be lit in the same round.
example : ¬Check (4, [(0, 1), (2, 3)], 2) [0, 0, 1, 1] := by
  decide

-- Adjacent vertices that burn in the same round do not light each other.
example : ¬Check (2, [(0, 1)], 2) [1, 1] := by
  decide

-- An endpoint of two edges cannot count twice towards the number of recorded vertices.
example : ¬Check (5, [(0, 1), (0, 2)], 2) [0, 1, 1] := by
  decide

-- A vertex cannot burn after the last round.
example : ¬Check (2, [(0, 1)], 2) [0, 2] := by
  decide

-- The instance cannot be a truncated frame.
example : graphBurningDec [true] = false := by
  have hx : bitDecode (α := GraphBurningInstance) [true] = none := rfl
  simp [graphBurningDec, hx]

end CSLibExtTest.Complexity.NPComplete.GraphBurningMemNP
