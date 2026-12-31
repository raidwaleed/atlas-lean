/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.L21LabelingMemNP

/-! # Tests of the L(2,1)-LABELING verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.L21Labeling

example : l21LabelingDec ∈ Cslib.Complexity.NP := l21Labeling_mem_NP

-- The path 0–1–2, with the first edge listed towards the middle and the other away from it.
private abbrev pathInput : L21LabelingInstance := (3, [(0, 1), (1, 2)], 3)

-- Labels `1, 3, a`. The integer 2 separates each adjacent pair for `a = 0` and `a = 1`.
private def pathRows (a : ℕ) : List Row :=
  [((0, 1), (1, 3), 2), ((1, 0), (3, 1), 2), ((1, 2), (3, a), 2), ((2, 1), (a, 3), 2)]

example : checkRows pathInput (pathRows 0) = true := by decide

example (a : ℕ) : check (pathInput, pathRows a) = checkRows pathInput (pathRows a) := rfl

example : check (pathInput, pathRows 0) = true := by decide

-- The same label on both leaves violates the distance-two constraint alone.
example : check (pathInput, pathRows 1) = false := by decide

-- Reject a repeated edge in either orientation or an out-of-range endpoint despite matching rows.
example : check ((3, [(0, 1), (1, 2), (0, 1)], 3), pathRows 0) = false := by decide

example : check ((3, [(0, 1), (1, 2), (1, 0)], 3), pathRows 0) = false := by decide

example : check ((2, [(0, 1), (1, 2)], 3), pathRows 0) = false := by decide

-- Omitting an orientation would let the two leaves escape comparison at their common neighbor.
example : checkRows pathInput ((pathRows 1).eraseIdx 1) = false := by decide

-- Neither an inconsistent label on a reversed edge nor a spurious separator is accepted.
example : checkRows (2, [(0, 1)], 3)
    [((0, 1), (0, 3), 2), ((1, 0), (3, 1), 2)] = false := by decide

example : checkRows (2, [(0, 1)], 3)
    [((0, 1), (2, 3), 2), ((1, 0), (3, 2), 2)] = false := by decide

-- Isolated vertices need no rows, but the vertex count and span bound must be positive.
example : check ((5, [], 1), []) = true := by decide

example : check ((0, [], 1), []) = false := by decide

example : check ((1, [], 0), []) = false := by decide

example : l21LabelingDec [true] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.L21Labeling
