/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoMemNP

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo

example : partitionIntoPerfectMatchingsTwoDec ∈ Cslib.Complexity.NP :=
  partitionIntoPerfectMatchingsTwo_mem_NP

-- A single edge can use a single colour, even when listed in reverse order.
example : Check (2, [(1, 0)], 2) [false, false] := by decide

-- An isolated vertex has no neighbour, and leaving it out of the colour list does not hide it.
example : ¬ Check (3, [(0, 1)], 2) [true, true, false] := by decide

example : ¬ Check (3, [(0, 1)], 2) [true, true] := by decide

-- The two endpoints of a single edge cannot use two colours.
example : ¬ Check (2, [(0, 1)], 2) [true, false] := by decide

-- Equality is checked at distinct positions, not just by edge-list membership.
example : ¬ Check (2, [(0, 1), (0, 1)], 2) [false, false] := by decide

-- An incomplete first frame is a no-instance.
example : partitionIntoPerfectMatchingsTwoDec [true] = false := rfl

#print axioms partitionIntoPerfectMatchingsTwo_mem_NP

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo
