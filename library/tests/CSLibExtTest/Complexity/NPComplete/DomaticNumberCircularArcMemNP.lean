/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DomaticNumberCircularArcMemNP

namespace MetaMathlibExt.Complexity.NPComplete.DomaticNumberCircularArc

example : domaticNumberCircularArcDec ∈ Cslib.Complexity.NP := domaticNumberCircularArc_mem_NP

-- An exponentially large independent set needs no rows.
example : check (2 ^ 60, [], 1) (0, []) = true := by decide

-- Two adjacent vertices of different colours, with one wrapping arc and one singleton.
example : check (2, [(1, 0)], 2) (0, [((0, 0), 2, 0), ((1, 1), 0, 0)]) = true := by decide

-- An occupied gap is harmless with both vertices listed, but not with a third vertex omitted.
example : check (2, [(0, 1)], 1) (0, [((0, 0), 2, 0), ((1, 0), 0, 1)]) = true := by decide
example : check (3, [(0, 1)], 1) (0, [((0, 0), 2, 0), ((1, 0), 0, 1)]) = false := by decide

-- Repeating a colour cannot disguise the lack of a second dominating block.
example : check (2, [(0, 1)], 2) (0, [((0, 0), 0, 0), ((1, 0), 0, 0)]) = false := by decide

-- The right row count alone does not certify that all vertices are present.
example : check (3, [(0, 1)], 2)
    (0, [((0, 0), 0, 0), ((1, 1), 0, 0), ((1, 1), 0, 0)]) = false := by decide

-- The edge list must not repeat an edge in either orientation.
example : check (2, [(0, 1), (0, 1)], 2)
    (0, [((0, 0), 2, 0), ((1, 1), 0, 0)]) = false := by decide
example : check (2, [(0, 1), (1, 0)], 2)
    (0, [((0, 0), 2, 0), ((1, 1), 0, 0)]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.DomaticNumberCircularArc
