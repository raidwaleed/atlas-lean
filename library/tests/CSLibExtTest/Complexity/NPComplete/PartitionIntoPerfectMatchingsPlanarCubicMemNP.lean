/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicMemNP

/-!
# Tests for partitions of planar cubic graphs into induced matchings
-/

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

private def edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

-- Each pair in the complete graph on four vertices induces a matching. A third label
-- may be unused. A triple and a singleton do not form a valid partition.
example : checkLabels (4, edges, 3) [0, 0, 1, 1] = true := by decide
example : checkLabels (4, edges, 3) [0, 0, 0, 1] = false := by decide
example : checkLabels (4, edges, 1) [0, 0, 1, 1] = false := by decide
example : checkLabels (4, edges, 2) [0, 0] = false := by decide

-- Duplicating an edge in either direction, or losing a neighbor, invalidates the input.
example : checkLabels (4, (0, 1) :: edges, 2) [0, 0, 1, 1] = false := by decide
example : checkLabels (4, (1, 0) :: edges, 2) [0, 0, 1, 1] = false := by decide
example : checkLabels (4, edges.tail, 2) [0, 1, 0, 1] = false := by decide
example : checkLabels (0, [], 0) [] = false := by decide

example : partitionIntoPerfectMatchingsPlanarCubicDec ∈ Cslib.Complexity.NP :=
  partitionIntoPerfectMatchingsPlanarCubic_mem_NP
