/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HornCoreMemNP

/-!
# HORN CORE membership tests

Check the Horn representation criterion for equal-width rows, the verifier on decoded values
and the handling of noncanonical binary naturals and truncated frames.
-/

namespace CSLibExtTest.Complexity.NPComplete.HornCoreMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HornCore

example : hornCoreDec ∈ Cslib.Complexity.NP := hornCore_mem_NP

private abbrev rows : List (List Bool) := [[true, false], [false, true], [false, false]]

-- The two incomparable rows require their meet; adding it suffices.
example : ¬∃ φ, IsHornModelSet 2 (rows.take 2) φ := by
  rw [exists_isHornModelSet_iff (by decide)]
  decide

example : ∃ φ, IsHornModelSet 2 rows φ := by
  rw [exists_isHornModelSet_iff (by decide)]
  decide

-- The certificate need not follow input order. The noncanonical code `[false]` denotes 2.
example : (bitDecode (α := HornCoreInstance) (delimit [false] ++ bitEncode (rows, (3 : ℕ)))).map
    (fun i => verify (i, rows.reverse)) = some true := by decide +kernel

example : verify ((2, rows, 2), rows.take 2) = false := by decide

-- Even a closed family of the right size must be a subset of the input.
example : verify ((2, rows, 1), [[true, true]]) = false := by decide

-- A repeated row cannot inflate the size of the candidate.
example : verify ((2, rows, 2), [[false, false], [false, false]]) = false := by decide

example : verify ((2, rows, 2), [[false, false]]) = false := by decide

-- There is one empty assignment, but the lower bound must still be positive.
example : verify ((0, [[]], 1), [[]]) = true := by decide

example : verify ((0, [[]], 0), []) = false := by decide

-- The input itself must have distinct rows of the specified width.
example : verify ((0, [[], []], 1), [[]]) = false := by decide

example : verify ((1, rows, 3), rows) = false := by decide

-- A truncated frame cannot supply an instance or a certificate.
example : hornCoreDec [true] = false := rfl

example : bitDecode (α := List (List Bool)) [true] = none := rfl

end CSLibExtTest.Complexity.NPComplete.HornCoreMemNP
