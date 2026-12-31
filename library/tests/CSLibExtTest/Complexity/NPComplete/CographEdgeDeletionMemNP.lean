/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CographEdgeDeletionMemNP

/-! # Tests for the COGRAPH EDGE DELETION verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion

example : cographEdgeDeletionDec ∈ Cslib.Complexity.NP := cographEdgeDeletion_mem_NP

-- A reversed pair cannot stand in for a deleted edge, nor can the two lists overlap.
example : partitionB [(0, 1)] [(1, 0)] [] = false := by decide

example : partitionB [(0, 1)] [(0, 1)] [(0, 1)] = false := by decide

-- It is not enough for both lists to be subsets: an edge cannot disappear for free.
example : partitionB [(0, 1), (1, 2)] [] [(1, 2)] = false := by decide

-- An induced path can traverse edges backwards. Closing the cycle destroys it.
example : hasPath [(1, 0), (1, 2), (3, 2)] = true := by decide

example : hasPath [(1, 0), (1, 2), (3, 2), (0, 3)] = false := by decide

-- Delete the only edge of a large sparse graph. The same certificate fails at budget zero.
example (k : ℕ) : check ((2 ^ 64, [(0, 1)], k), [(0, 1)], []) = true ↔ 1 ≤ k := by
  simp [check, simpleB, partitionB, hasPath, Nat.one_le_iff_ne_zero]

end MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion
