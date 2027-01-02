/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinaryMemNP

/-! # Tests for full binary isomorphic spanning tree membership -/

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary

example : isomorphicSpanningTreeFullBinaryDec ∈ Cslib.Complexity.NP :=
  isomorphicSpanningTreeFullBinary_mem_NP

-- Entry `v` of a table holds the image and the depth of the pattern vertex `v`.
example : Good (1, [], 1, []) [(0, 0)] := by decide

-- Zero must be covered even if there are no pattern edges.
example : ¬ Good (1, [], 1, []) [] := by decide

-- The middle vertex of the pattern goes to the last vertex of the host.
private abbrev triple : IsomorphicSpanningTree.IsomorphicSpanningTreeInstance :=
  (3, [(2, 0), (1, 2)], 3, [(0, 1), (1, 2)])

example : Good triple [(0, 0), (2, 1), (1, 2)] := by decide

-- Identifying the two leaves preserves edges but fails injectivity.
example : ¬ Good triple [(0, 0), (2, 1), (0, 2)] := by decide

-- The depths must lead every vertex to zero.
example : ¬ Good triple [(0, 0), (2, 1), (1, 1)] := by decide

-- A triangle with an isolated vertex has the right number of edges but is not connected.
example : ¬ ∃ d₁ < 4, ∃ d₂ < 4, ∃ d₃ < 4, Good (4, [(1, 2), (2, 3), (3, 1)], 4,
    [(1, 2), (2, 3), (3, 1)]) [(0, 0), (1, d₁), (2, d₂), (3, d₃)] := by decide

-- A four-vertex path has two degree-two vertices, not one.
example : ¬ Shape [(0, 1), (1, 2), (2, 3)] [0, 1, 2, 3] := by
  simp [Shape, Linked]

-- The root has two neighbours, and one of its children has degree three.
example : Shape [(0, 1), (0, 2), (1, 3), (1, 4)] [0, 1, 2, 3, 4] := by
  simp [Shape, Linked]

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary
