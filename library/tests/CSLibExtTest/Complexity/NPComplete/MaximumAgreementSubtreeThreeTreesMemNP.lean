/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesMemNP

/-! # Tests for the three-tree agreement verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesMemNP

open MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees

example : maximumAgreementSubtreeThreeTreesDec ∈ Cslib.Complexity.NP :=
  maximumAgreementSubtreeThreeTrees_mem_NP

private def star : List (List ℕ) := [[0], [1], [2], [2, 1, 0]]

private def input (t : List (List ℕ)) (k : ℕ) : MaximumAgreementSubtreeThreeTreesInstance :=
  (3, star, t, star, k)

-- Repeated entries and clusters do not matter. Removing leaf 1 collapses the extra cluster
-- onto the singleton {0} and makes the singleton {1} disappear.
private def resolved : List (List ℕ) := [1, 0, 1] :: [2] :: star

example : check (input resolved 2) [0, 2] = true := by decide +kernel

-- The extra cluster does matter on the full leaf set.
example : check (input resolved 2) [0, 1, 2] = false := by decide +kernel

example : check (input resolved 3) [0, 2] = false := by decide +kernel

example : check (input resolved 0) [] = true := by decide +kernel

-- Repeating a leaf cannot increase the size of the agreement set.
example : check (input star 2) [0, 0] = false := by decide +kernel

-- Malformed hierarchies must fail even when all restrictions are empty.
example : check (input ([1, 2] :: resolved) 0) [] = false := by decide +kernel

example : check (input ([3] :: star) 0) [] = false := by decide +kernel

-- The selected leaves may come in any order, and entries that are not leaves are ignored.
example : check (input resolved 2) [2, 7, 0, 2] = true := by decide +kernel

example : check (input resolved 3) [2, 7, 0, 2] = false := by decide +kernel

-- A huge number of leaves is rejected without listing them.
example : check (10 ^ 100, star, star, star, 0) [] = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesMemNP
