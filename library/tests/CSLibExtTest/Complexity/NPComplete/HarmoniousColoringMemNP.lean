/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HarmoniousColoringMemNP

/-!
# HARMONIOUS COLORING belongs to NP: tests

The verifier of the membership proof on decoded instances: the triangle `0 1 2` with the pendant
edge `23`, written as the edges `10`, `21`, `02` and `32`. A certificate lists the colors of the
endpoints `1, 0, 2, 1, 0, 2, 3, 2`. Four colors pass. Three colors fail in two ways: the color pair
of one edge is that of another one reversed, or the same. Only the entry at the first occurrence of
a vertex gives its color, a missing entry counts as the color `0`, and every entry has to be below
`K`. With no vertices, the verifier rejects `K = 0`.
-/

namespace CSLibExtTest.Complexity.NPComplete.HarmoniousColoringMemNP

open MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring

-- The triangle `0 1 2` and the pendant edge `23`, with `K` colors.
local notation "pendantTriangle " K =>
  ((4, [(1, 0), (2, 1), (0, 2), (3, 2)], K) : HarmoniousColoringInstance)

-- The colors `0, 1, 2, 3` of the vertices `0, 1, 2, 3` give the four edges four color pairs.
example : check (pendantTriangle 4, [1, 0, 2, 1, 0, 2, 3, 2]) = true := by
  decide

-- The colors `0, 1, 2, 1` form a proper coloring, and the edges `21` and `32` get the color pairs
-- `(2, 1)` and `(1, 2)`.
example : check (pendantTriangle 3, [1, 0, 2, 1, 0, 2, 1, 2]) = false := by
  decide

-- The colors `0, 1, 2, 0` form a proper coloring, and the edges `02` and `32` both get the color
-- pair `(0, 2)`.
example : check (pendantTriangle 3, [1, 0, 2, 1, 0, 2, 0, 2]) = false := by
  decide

-- The last entry, at the third occurrence of the vertex `2`, does not change the color `2` of this
-- vertex.
example : check (pendantTriangle 4, [1, 0, 2, 1, 0, 2, 3, 1]) = true := by
  decide

-- The vertex `3` has no entry and gets the color `0`, which is also the color of the vertex `0`.
example : check (pendantTriangle 4, [1, 0, 2, 1, 0, 2]) = false := by
  decide

-- The color `3` of the vertex `3` is not below `K = 3`.
example : check (pendantTriangle 3, [1, 0, 2, 1, 0, 2, 3, 2]) = false := by
  decide

-- The edge `01` is listed in both orientations, so the instance is malformed.
example : check ((2, [(0, 1), (1, 0)], 2), [0, 1, 1, 0]) = false := by
  decide

-- No vertices and no edges: the empty certificate passes for `K = 1`, and for `K = 0` the instance
-- is malformed.
example : check ((0, [], 1), []) = true ∧ check ((0, [], 0), []) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.HarmoniousColoringMemNP
