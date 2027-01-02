/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinesweeperMemNP

/-!
# Tests for the Minesweeper verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.Minesweeper

open MetaMathlibExt.BitstringEncoding

-- One mine can serve two clues. Listing it twice still counts it once at each clue.
example : check (1, 3, [(0, 0, 1), (0, 2, 1)]) [(0, 1), (0, 1)] = true := by decide

-- Two copies cannot satisfy a clue of two.
example : check (2, 2, [(0, 0, 2)]) [(1, 1), (1, 1)] = false := by decide

-- A clue cannot itself be mined, even when its neighbour count is correct.
example : check (1, 1, [(0, 0, 0)]) [(0, 0)] = false := by decide

-- An out-of-bounds mine must not supply a missing neighbour at the edge.
example : check (1, 1, [(0, 0, 1)]) [(0, 1)] = false := by decide

-- The empty board has a consistent empty placement.
example : check (0, 0, []) [] = true := by decide

-- The row bound is two, encoded without its final high bit.
example : (bitDecode (α := MinesweeperInstance)
    (delimit [false] ++ (delimit [true] ++ bitEncode ([(1, 0, 1)] : List Clue)))).any
    (fun i => check i [(0, 0)]) = true := by decide

example : (bitDecode (α := MinesweeperInstance) [true]).any (fun i => check i []) = false := by
  decide

example : minesweeperDec ∈ Cslib.Complexity.NP := minesweeper_mem_NP

end MetaMathlibExt.Complexity.NPComplete.Minesweeper
