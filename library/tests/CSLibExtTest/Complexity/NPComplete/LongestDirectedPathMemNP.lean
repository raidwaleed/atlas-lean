/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LongestDirectedPathMemNP

/-!
# Tests for the LONGEST DIRECTED PATH verifier

Check the weight threshold on a sparse instance, arc weights, truncated paths, repeated vertices,
duplicate ordered pairs with different weights and malformed inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.LongestDirectedPathMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath

example : longestDirectedPathDec ∈ Cslib.Complexity.NP := longestDirectedPath_mem_NP

private abbrev sparse : LongestDirectedPathInstance :=
  (2 ^ 40, [(0, 1, 3), (1, 2, 5), (1, 0, 2)], 8, 0, 2)

-- The two arcs attain the threshold exactly; no enumeration of the vertex set is needed.
example : Check sparse [(0, 1, 3), (1, 2, 5)] := by decide

-- The same path fails when the threshold is one more.
example : ¬ Check (2 ^ 40, [(0, 1, 3), (1, 2, 5), (1, 0, 2)], 9, 0, 2) [(0, 1, 3), (1, 2, 5)] := by
  decide

-- A truncated certificate cannot pass even on this yes-instance.
example : ¬ Check sparse [(0, 1, 3)] := by decide

-- Increasing the first weight above the listed arc length fails the check.
example : ¬ Check sparse [(0, 1, 4), (1, 2, 5)] := by decide

-- All arcs of this walk are listed, but it revisits 0 and 1.
example : ¬ Check sparse [(0, 1, 3), (1, 0, 2), (0, 1, 3), (1, 2, 5)] := by decide

example (c : List (ℕ × ℕ × ℕ)) : ¬ Check (2, [(0, 1, 3), (0, 1, 4)], 3, 0, 1) c := by
  simp [Check, WellFormed]

example : longestDirectedPathDec [true] = false := by
  have h : bitDecode (α := LongestDirectedPathInstance) [true] = none := rfl
  simp [longestDirectedPathDec, h]

end CSLibExtTest.Complexity.NPComplete.LongestDirectedPathMemNP
