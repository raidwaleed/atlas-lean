/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsComplete

open MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted

namespace MathlibExtTest.Combinatorics.Enumerative.SchreierTypeSetsComplete

/-- Positive nonzero tests for `stronglySparseStrongCount_eq_noSmallNoEven`. -/
example : stronglySparseStrongCount 6 1 = partitionNoSmallNoEvenCount 5 1 :=
  stronglySparseStrongCount_eq_noSmallNoEven 6 1 (by decide) (by decide)

example : stronglySparseStrongCount 6 1 = 6 := by decide

example : stronglySparseStrongCount 7 2 = partitionNoSmallNoEvenCount 6 2 :=
  stronglySparseStrongCount_eq_noSmallNoEven 7 2 (by decide) (by decide)

example : stronglySparseStrongCount 7 2 = 5 := by decide

/-- Genuine negative boundary test: `stronglySparseStrongCount_eq_noSmallNoEven` fails at `l = 0`
because `stronglySparseStrongCount 2 0 = 2 ≠ 1 = partitionNoSmallNoEvenCount 1 0`. -/
example : stronglySparseStrongCount 2 0 ≠ partitionNoSmallNoEvenCount 1 0 := by
  have h1 : stronglySparseStrongCount 2 0 = 2 := by decide
  have h2 : partitionNoSmallNoEvenCount 1 0 ≤ 1 := by
    unfold partitionNoSmallNoEvenCount
    have hle : (Nat.Partition.restricted 1
        (fun x => ¬ (2 ≤ x ∧ x ≤ 0) ∧ (Even x → x ≤ 2 * 0))).card ≤
        Fintype.card (Nat.Partition 1) := Finset.card_le_univ _
    have hcard : Fintype.card (Nat.Partition 1) = 1 := Fintype.card_unique
    omega
  omega

end MathlibExtTest.Combinatorics.Enumerative.SchreierTypeSetsComplete
