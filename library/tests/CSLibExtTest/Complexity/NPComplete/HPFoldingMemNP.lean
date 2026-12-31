/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.HPFoldingMemNP

/-!
# Tests for the square-lattice HP verifier

Three sides of a unit square bring the two ends of `HPPH` into contact. This contact counts only
once. A residue without a listed site is placed at the origin, so omitting the last site makes it
collide with the first residue.
-/

namespace CSLibExtTest.Complexity.NPComplete.HPFoldingMemNP

open MetaMathlibExt.Complexity.NPComplete.HPFolding

example : hpFoldingDec 2 ∈ Cslib.Complexity.NP := hpFolding2D_mem_NP

private def square : List (ℕ × ℕ) := [(0, 0), (1, 0), (1, 1), (0, 1)]

private def input (k : ℕ) : HPFoldingInstance := ([true, false, false, true], k)

example : check (input 1, square) = true := by
  decide +kernel

example : check (input 2, square) = false := by
  decide +kernel

example : check (input 0, square.take 3) = false := by
  decide +kernel

example : check (input 0, [(0, 0), (1, 0), (0, 0), (0, 1)]) = false := by
  decide +kernel

example : check (input 0, [(0, 0), (1, 1), (1, 2), (0, 2)]) = false := by
  decide +kernel

example : check (([], 0), []) = true := by
  decide +kernel

example : hpFoldingDec 2 [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.HPFoldingMemNP
