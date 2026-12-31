/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesMemNP

/-!
# PARTITION INTO TRIANGLES: membership and certificate checks
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoTrianglesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles

example : partitionIntoTrianglesDec ∈ Cslib.Complexity.NP := partitionIntoTriangles_mem_NP

-- The empty partition covers the empty graph.
example : check ((0, []), []) = true := by
  simp [check_iff, WellFormed, Valid]

-- The empty bit string is not an encoding of the empty graph.
example : partitionIntoTrianglesDec [] = false := by
  have hx : bitDecode (α := PartitionIntoTrianglesInstance) [] = none := by decide +kernel
  simp [partitionIntoTrianglesDec, hx]

private abbrev cycle : PartitionIntoTrianglesInstance := (3, [(0, 1), (1, 2), (2, 0)])

-- The vertices of a triple match the incident edges in either orientation.
example : check (cycle, [[2, 0, 1]]) = true := by
  simp [check_iff, WellFormed, Valid, Triangle]

-- Two copies of vertex 2 cannot stand in for two distinct vertices.
example : check (cycle, [[2, 2, 1]]) = false := by
  simp [← Bool.not_eq_true, check_iff, Valid]

-- Two genuine triangles of the right total size still cannot share a vertex.
example : check ((6, cycle.2 ++ [(2, 3), (3, 4), (4, 2)]), [[0, 1, 2], [2, 3, 4]]) = false := by
  simp [← Bool.not_eq_true, check_iff, Valid]

-- Covering all vertices is not sufficient when the closing edge is missing.
example : check ((3, [(0, 1), (1, 2)]), [[0, 1, 2]]) = false := by
  simp [← Bool.not_eq_true, check_iff, Valid, Triangle]

-- A reversed duplicate edge invalidates an otherwise feasible instance.
example : check ((3, (1, 0) :: cycle.2), [[0, 1, 2]]) = false := by
  simp [← Bool.not_eq_true, check_iff, WellFormed]

end CSLibExtTest.Complexity.NPComplete.PartitionIntoTrianglesMemNP
