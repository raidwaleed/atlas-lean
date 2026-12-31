/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionMemNP

/-! # Certificates for rooted directed path graph completion -/

namespace CSLibExtTest.Complexity.NPComplete.RootedDirectedPathGraphCompletionMemNP

open MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion

private def star (k : ℕ) : RootedDirectedPathGraphCompletionInstance := (1000, [(0, 1), (0, 2)], k)

-- The centre runs from the root to its child, and each leaf stays at one of these two nodes. The
-- other 997 vertices need no rows.
private def rows : List Row := [(0, 0, [0, 1]), (1, 0, [0]), (2, 1, [0, 1])]

example : Accept (star 0) ([], rows) := by decide

-- Three paths at the root also join the leaves. That edge must be listed and within the budget.
private def triangle : List Row := [(0, 0, [0]), (1, 0, [0]), (2, 0, [0])]

example : Accept (star 1) ([(1, 2)], triangle) := by decide

example : ¬Accept (star 0) ([(1, 2)], triangle) := by decide

example : ¬Accept (star 1) ([], triangle) := by decide

-- The centre does not meet the second leaf.
example : ¬Accept (star 0) ([], [(0, 0, [0]), (1, 0, [0]), (2, 1, [0, 1])]) := by decide

-- The second leaf has no row.
example : ¬Accept (star 0) ([], [(0, 0, [0]), (1, 0, [0])]) := by decide

-- No chain contains the root.
example : ¬Accept (star 1) ([(1, 2)], [(0, 1, [1]), (1, 1, [1]), (2, 1, [1])]) := by decide

-- The chain of the first leaf misses its apex.
example : ¬Accept (star 0) ([], [(0, 0, [0, 1]), (1, 1, [0]), (2, 0, [0])]) := by decide

-- The centre and the second leaf share the label `2` but disagree below it.
example : ¬Accept (star 0) ([], [(0, 0, [0, 1, 2]), (1, 1, [0, 1]), (2, 2, [0, 2])]) := by decide

-- An edge listed in both orientations is malformed.
example : ¬Accept (2, [(0, 1), (1, 0)], 0) ([], [(0, 0, [0]), (1, 0, [0])]) := by decide

-- The empty string is not the encoding of an instance.
example : rootedDirectedPathGraphCompletionDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.RootedDirectedPathGraphCompletionMemNP
