/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteMemNP

/-!
# Tests for ACHROMATIC NUMBER of complements of bipartite graphs

Graphs with at most one edge and at most three vertices: the list of the vertices on one side, the
palette bound and the requirement that every two colors meet on an edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.AchromaticNumberCoBipartiteMemNP

open MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite

example : achromaticNumberCoBipartiteDec ∈ Cslib.Complexity.NP :=
  achromaticNumberCoBipartite_mem_NP

-- The complement of one edge plus an isolated vertex is the path `0 - 2 - 1`. Vertices `0` and
-- `1` share a side, and the isolated vertex repeats a color.
example : Check (3, [(0, 1)], 2) (2, [0, 1, 0], [2]) := by decide

-- The list may hold either side, and a repeated entry is harmless.
example : Check (3, [(0, 1)], 2) (2, [0, 1, 0], [0, 1, 0]) := by decide

-- A third color on the isolated vertex meets neither of the others on an edge.
example : ¬Check (3, [(0, 1)], 3) (3, [0, 1, 2], [2]) := by decide

-- Two non-adjacent vertices cannot share a side.
example : ¬Check (3, [(0, 1)], 2) (2, [0, 1, 0], [1, 2]) := by decide

-- Every vertex needs a color.
example : ¬Check (3, [(0, 1)], 2) (2, [0, 1], [2]) := by decide

-- The endpoints of an edge need different colors.
example : ¬Check (2, [(0, 1)], 1) (1, [0, 0], []) := by decide

-- One color suffices for an edgeless graph on two vertices, whose complement is an edge.
example : Check (2, [], 1) (1, [0, 0], [1]) := by decide

-- Three vertices without edges have a triangle as complement.
example : ¬Check (3, [], 1) (1, [0, 0, 0], [1]) := by decide

-- The palette may not exceed the number of vertices, and the bound must be positive.
example : Check (2, [(0, 1)], 2) (2, [0, 1], []) := by decide
example : ¬Check (2, [(0, 1)], 2) (3, [0, 1], []) := by decide
example : ¬Check (2, [(0, 1)], 0) (2, [0, 1], []) := by decide

-- The decision problem rejects an undecodable input.
example : achromaticNumberCoBipartiteDec [true] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.AchromaticNumberCoBipartiteMemNP
