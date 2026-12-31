/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwoMemNP

/-!
# Tests for the bottleneck tour verifier with distances 1 and 2
-/

namespace CSLibExtTest.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwoMemNP

open MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesman
  (BottleneckTravelingSalesmanInstance)
open MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwo

example : bottleneckTravelingSalesmanDistancesOneTwoDec ∈ Cslib.Complexity.NP :=
  bottleneckTravelingSalesmanDistancesOneTwo_mem_NP

-- A one-city tour uses its diagonal entry, but zero cities are not allowed.
example : check (1, [[0]], 1) [0] = true := by decide

example : check (0, [], 1) [] = false := by decide

-- The return edge alone exceeds the smaller bound.
private def triangle (k : ℕ) : BottleneckTravelingSalesmanInstance :=
  (3, [[0, 1, 2], [1, 0, 1], [2, 1, 0]], k)

example : check (triangle 1) [0, 1, 2] = false := by decide

example : check (triangle 2) [2, 1, 0] = true := by decide

-- A tour cannot visit a city twice, skip a city, or visit a city that does not exist.
example : check (triangle 2) [0, 2, 2] = false := by decide

example : check (triangle 2) [0, 1] = false := by decide

example : check (triangle 2) [0, 1, 3] = false := by decide

-- A large enough bound does not excuse a forbidden distance or an asymmetric matrix.
example : check (2, [[0, 3], [3, 0]], 3) [1, 0] = false := by decide

example : check (2, [[0, 1], [2, 0]], 2) [1, 0] = false := by decide

end CSLibExtTest.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwoMemNP
