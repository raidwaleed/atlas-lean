/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TilepaintMemNP

namespace MetaMathlibExt.Complexity.NPComplete.Tilepaint

example : tilepaintDec ∈ Cslib.Complexity.NP := tilepaint_mem_NP

-- Two L-shaped tiles, only one painted.
example : Accept ([[8, 8, 0], [8, 0, 0]], [2, 1], [2, 1, 0])
    ([8], [[0, 1, 1], [1, 1, 0]]) := by decide

-- Counting just columns 0 and 2 would miss the black cell in column 1.
example : ¬Accept ([[0, 1, 2]], [0], [0, 1, 0]) ([1], [[0, 0, 0]]) := by decide

-- Two disconnected pieces of one tile cannot both be roots.
example : ¬Tree [[8, 0, 8]] [[0, 0, 0]] [0] [0, 1, 2] := by decide

-- The computed counts for an all-black pair increase at both cells, not just at the end.
example : let counts := (List.range 3).map fun n => tally n (fun _ => true)
    counts = [0, 1, 2] ∧ counts ≠ [0, 0, 2] := by decide

-- The witness may list a tile once per black cell. Each column still counts just one cell.
example : Accept ([[8, 8]], [2], [1, 1]) ([8, 8], [[0, 1]]) := by decide
example : ¬Accept ([[8, 8]], [2], [0, 2]) ([8, 8], [[0, 1]]) := by decide

end MetaMathlibExt.Complexity.NPComplete.Tilepaint
