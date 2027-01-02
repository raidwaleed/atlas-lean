/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TetravexMemNP

/-! # Position certificates for Tetravex -/

namespace MetaMathlibExt.Complexity.NPComplete.Tetravex

-- In tile order: bottom right, top left, top right, bottom left.
private def positions : List Point := [(1, 1), (0, 0), (1, 0), (0, 1)]

-- Vary the two labels of the top left tile that face its neighbours.
private def square (right bottom : ℕ) : List Tile :=
  [(3, 0, 0, 4), (0, right, bottom, 0), (0, 0, 3, 1), (2, 4, 0, 0)]

example : check 2 (square 1 2) positions = true := by decide
example : check 2 (square 0 2) positions = false := by decide
example : check 2 (square 1 0) positions = false := by decide

-- Equal tiles are distinct occurrences. The certificate must not repeat, omit or
-- put a position outside the board, even when every edge matches.
private def repeated : List Tile := List.replicate 4 (0, 0, 0, 0)

example : check 2 repeated positions = true := by decide
example : check 2 repeated [(0, 0), (1, 0), (0, 1), (0, 1)] = false := by decide
example : check 2 repeated [(0, 0), (1, 0), (0, 1)] = false := by decide
example : check 2 repeated [(0, 0), (1, 0), (0, 1), (1, 2)] = false := by decide

example : check 0 [] [] = true := by decide
example : check 1 [] [] = false := by decide

example : tetravexDec ∈ Cslib.Complexity.NP := tetravex_mem_NP

end MetaMathlibExt.Complexity.NPComplete.Tetravex
