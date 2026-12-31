/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumRootedTripletsConsistencyMemNP

/-!
# Tests for the sparse rooted triplet verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumRootedTripletsConsistencyMemNP

open MetaMathlibExt.Complexity.NPComplete.MaximumRootedTripletsConsistency

example : maximumRootedTripletsConsistencyDec ∈ Cslib.Complexity.NP :=
  maximumRootedTripletsConsistency_mem_NP

-- A zero threshold needs no clusters, regardless of how many species there are.
example (n : ℕ) (hn : 0 < n) : check (n, [], 0) [] = true := by
  simp [check, hn]

-- One cluster can witness two triplets; no other leaves need appear in the certificate.
example : check (100, [(0, 1, 2), (0, 1, 3)], 2) [[0, 1]] = true := by decide

-- Clusters that witness their triplets separately but cross are rejected.
example : check (3, [(0, 1, 2), (0, 2, 1)], 2) [[0, 1], [0, 2]] = false := by decide

-- One of these clusters alone displays only one of the two triplets, fewer than the threshold.
example : check (3, [(0, 1, 2), (0, 2, 1)], 2) [[0, 1]] = false := by decide

-- A triplet cannot be counted twice: an instance that lists it twice is rejected.
example : check (3, [(0, 1, 2), (0, 1, 2)], 2) [[0, 1]] = false := by decide

end CSLibExtTest.Complexity.NPComplete.MaximumRootedTripletsConsistencyMemNP
