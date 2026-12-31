/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoP3sMemNP

/-!
# Tests for the path partition verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoP3sMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s

example : partitionIntoP3sDec ∈ Cslib.Complexity.NP := partitionIntoP3s_mem_NP

example : check (0, []) [] = true := by decide

-- Edges can be traversed backwards and the path need not be induced.
example : check (3, [(1, 0), (2, 1), (0, 2)]) [(0, 1, 2)] = true := by decide

-- The triples themselves enumerate the vertices, in any order.
example : check (6, [(0, 1), (1, 2), (3, 4), (4, 5)]) [(5, 4, 3), (0, 1, 2)] = true := by
  decide

-- Two paths have six slots but both use vertex 2 and neither uses vertex 5.
example : check (6, [(0, 1), (1, 2), (2, 3), (3, 4)]) [(0, 1, 2), (2, 3, 4)] = false := by
  decide

-- Even without repeats, too few triples leave vertices uncovered.
example : check (6, [(0, 1), (1, 2), (2, 3), (3, 4)]) [(0, 1, 2)] = false := by decide

-- A triple with all vertices but only one edge fails the path test.
example : check (3, [(0, 1)]) [(0, 1, 2)] = false := by decide

-- A path does not excuse a malformed edge list.
example : check (3, [(0, 1), (1, 2), (1, 0)]) [(0, 1, 2)] = false := by decide
example : check (3, [(0, 1), (1, 2), (0, 1)]) [(0, 1, 2)] = false := by decide
example : check (3, [(0, 1), (1, 2), (2, 2)]) [(0, 1, 2)] = false := by decide
example : check (3, [(0, 1), (1, 3)]) [(0, 1, 3)] = false := by decide

example : partitionIntoP3sDec [true] = false := rfl
example : bitDecode (α := Certificate) [true] = none := rfl

end CSLibExtTest.Complexity.NPComplete.PartitionIntoP3sMemNP
