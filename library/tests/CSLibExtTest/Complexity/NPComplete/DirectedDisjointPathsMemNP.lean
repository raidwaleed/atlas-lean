/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DirectedDisjointPathsMemNP

/-!
# Tests for the directed disjoint paths verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedDisjointPathsMemNP

open MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths

private def accepts (i : DirectedDisjointPathsInstance) (paths : List (List ℕ)) : Bool :=
  decide (Valid i paths)

-- No terminals require no paths; equal endpoints admit a singleton but not an empty path.
example : accepts (0, [], []) [] = true ∧ accepts (1, [], [(0, 0)]) [[0]] = true ∧
    accepts (1, [], [(0, 0)]) [[]] = false ∧ accepts (1, [], [(0, 0)]) [] = false := by
  decide +kernel

-- A singleton at an internal vertex conflicts with an otherwise valid path.
example : accepts (4, [(0, 1), (1, 2)], [(0, 2), (3, 3)]) [[0, 1, 2], [3]] = true ∧
    accepts (4, [(0, 1), (1, 2)], [(0, 2), (1, 1)]) [[0, 1, 2], [1]] = false := by
  decide +kernel

-- Reversed arcs, a wrong target, a repeated vertex and an out-of-range endpoint.
example : accepts (2, [(1, 0)], [(0, 1)]) [[0, 1]] = false ∧
    accepts (2, [(0, 1)], [(0, 0)]) [[0, 1]] = false ∧
    accepts (2, [(0, 1), (1, 0)], [(0, 0)]) [[0, 1, 0]] = false ∧
    accepts (1, [], [(1, 1)]) [[1]] = false := by
  decide +kernel

-- Vertex 2 repeated on two paths, and a repeated arc.
example : accepts (3, [], [(2, 2), (2, 2)]) [[2], [2]] = false ∧
    accepts (3, [(0, 2), (0, 2)], [(0, 2)]) [[0, 2]] = false := by
  decide +kernel

-- The empty bit string encodes no instance.
example : directedDisjointPathsDec [] = false := rfl

example : directedDisjointPathsDec ∈ Cslib.Complexity.NP := directedDisjointPaths_mem_NP

end CSLibExtTest.Complexity.NPComplete.DirectedDisjointPathsMemNP
