/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinityMemNP

/-!
# Tests of the L∞ traveling salesman verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinity

example : geometricTravelingSalesmanLInfinityDec ∈ Cslib.Complexity.NP :=
  geometricTravelingSalesmanLInfinity_mem_NP

-- The points are (-1, 0) and (1, 1). The return edge costs another two units.
private def twoPoints : List Site := [((0, 1), (0, 0)), ((1, 0), (1, 0))]

example : check (twoPoints, 4) [1, 0] = true := by decide
example : check (twoPoints, 3) [1, 0] = false := by decide
example : check (twoPoints, 4) [0, 0] = false := by decide
example : check (twoPoints, 4) [0, 2] = false := by decide

-- Two encodings of (0, 0) do not give distinct points.
example : check ([((0, 0), (0, 0)), ((1, 1), (0, 0))], 2) [0, 1] = false := by decide

-- A singleton has a tour of length zero, but the bound must be positive.
example : check ([((0, 0), (0, 0))], 1) [0] = true := by decide
example : check ([((0, 0), (0, 0))], 0) [0] = false := by decide
example : check ([], 1) [] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinity
