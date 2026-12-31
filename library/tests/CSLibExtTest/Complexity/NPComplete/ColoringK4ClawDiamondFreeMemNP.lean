/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ColoringK4ClawDiamondFreeMemNP

/-! # Tests for the verifier of GRAPH K-COLORABILITY on (K_4, claw, diamond)-free graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree

example : coloringK4ClawDiamondFreeDec ∈ Cslib.Complexity.NP :=
  coloringK4ClawDiamondFree_mem_NP

-- The verifier of `coloringK4ClawDiamondFree_mem_NP` on an instance and on the certificate made
-- from the colours of the two endpoints of each listed edge.
private def run (i : GraphColoring.GraphColoringInstance) (w : List (ℕ × ℕ)) : Bool :=
  check (i, w.map Prod.fst ++ w.map Prod.snd)

-- A triangle with colours `0, 1, 2` passes with exactly three colours.
example : run (3, [(0, 1), (1, 2), (0, 2)], 3) [(0, 1), (1, 2), (0, 2)] = true := by decide

-- The same certificate fails with two colours.
example : run (3, [(0, 1), (1, 2), (0, 2)], 2) [(0, 1), (1, 2), (0, 2)] = false := by decide

-- A certificate giving vertex `1` two colours fails: the first colour of each vertex counts, and the
-- adjacent vertices `0` and `2` get the same one.
example : run (3, [(0, 1), (1, 2), (0, 2)], 3) [(0, 1), (2, 0), (0, 2)] = false := by decide

-- The claw is properly coloured with two colours, but it is excluded.
example : ([(0, 1), (0, 2), (0, 3)].all fun e =>
    color [(0, 1), (0, 2), (0, 3)] [0, 0, 0, 1, 1, 1] e.1 !=
      color [(0, 1), (0, 2), (0, 3)] [0, 0, 0, 1, 1, 1] e.2) = true := by decide

example : run (4, [(0, 1), (0, 2), (0, 3)], 2) [(0, 1), (0, 1), (0, 1)] = false := by decide

-- The check of three neighbours fails on the diamond, but not on the triangle.
example : onePair (arcs [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) = false := by decide

example : onePair (arcs [(0, 1), (1, 2), (0, 2)]) = true := by decide

-- `K_4`, coloured `0, 1, 2, 3`, is excluded.
example : run (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4)
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] = false := by decide

-- An edgeless instance with `2 ^ 40` vertices passes: no check enumerates the vertices.
example : run (2 ^ 40, [], 1) [] = true := by decide

end MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree
