/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PathPuzzleMemNP

/-! # Path certificates, including the one-cell and repeated-cell cases -/

namespace MetaMathlibExt.Complexity.NPComplete.PathPuzzle

open MetaMathlibExt.BitstringEncoding (bitDecode)

example : pathPuzzleDec ∈ Cslib.Complexity.NP := pathPuzzle_mem_NP

-- Distinct doors at the same cell allow a zero-edge walk, not an empty certificate.
example : Check ([1], [1], ((0, 0), 0), ((0, 0), 2)) [(0, 0)] := by decide

example : ¬ Check ([1], [1], ((0, 0), 0), ((0, 0), 2)) [] := by decide

-- A turn at the top right. The second row contains just the exit.
private def corner (r : ℕ) : PathPuzzleInstance := ([2, r], [1, 2], ((0, 0), 0), ((1, 1), 3))

example : Check (corner 1) [(0, 0), (0, 1), (1, 1)] := by decide

example : ¬ Check (corner 2) [(0, 0), (0, 1), (1, 1)] := by decide

-- These certificates meet the counts and endpoints but jump diagonally or revisit a cell.
example : ¬ Check ([1, 1], [1, 1], ((0, 0), 0), ((1, 1), 3)) [(0, 0), (1, 1)] := by decide

example : ¬ Check ([3], [2, 1], ((0, 0), 0), ((0, 0), 2)) [(0, 0), (0, 1), (0, 0)] := by decide

-- Reversing the walk preserves both sets of clues but swaps the doors.
example : ¬ Check (corner 1) [(1, 1), (0, 1), (0, 0)] := by decide

-- A truncated input does not decode, so the problem rejects it.
example : pathPuzzleDec [true] = false := by
  have h : bitDecode (α := PathPuzzleInstance) [true] = none := rfl
  simp [pathPuzzleDec, h]

#print axioms pathPuzzle_mem_NP

end MetaMathlibExt.Complexity.NPComplete.PathPuzzle
