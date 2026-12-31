/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKMemNP

/-! # Tests for the short edge-disjoint paths verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths
open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK

example (K : ℕ) (hk : 5 ≤ K) : fixedBoundDec K ∈ Cslib.Complexity.NP :=
  maximumLengthBoundedEdgeDisjointPathsFixedK_mem_NP K hk

-- The direct edge is stored backwards; the second walk goes through vertex 1.
private abbrev triangle : FixedBoundInstance := (5, [(2, 0), (0, 1), (1, 2)], 0, 2, 2)

example : check 5 triangle [[], [1]] := by
  unfold check WellFormed Uses Apart
  decide +kernel

-- Two copies of the direct walk do not suffice, even though both have empty interior.
example : ¬ check 5 triangle [[], []] := by
  unfold check WellFormed Uses Apart
  decide +kernel

-- The two walks traverse the middle edge in opposite directions.
example : ¬ Apart 0 2 [1, 3] [3, 1] := by
  unfold Apart
  decide +kernel

-- The vertex 2 has two different codes. Neither one can hide a repeated edge.
example : simple (bitEncode (5 : ℕ))
    (delimit (delimit [] ++ [false]) ++ delimit (delimit [] ++ [false, true])) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKMemNP
