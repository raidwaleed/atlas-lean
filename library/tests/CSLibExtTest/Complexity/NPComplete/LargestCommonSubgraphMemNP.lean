/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LargestCommonSubgraphMemNP

/-!
# Tests for LARGEST COMMON SUBGRAPH membership in NP

The certificate need not mention isolated vertices. It must respect the number of vertices,
be injective on the endpoints and count each edge at most once.
-/

namespace CSLibExtTest.Complexity.NPComplete.LargestCommonSubgraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LargestCommonSubgraph

example : largestCommonSubgraphDec ∈ Cslib.Complexity.NP := largestCommonSubgraph_mem_NP

-- Only two vertices out of a million need to be listed. The image edge is stored backwards.
private abbrev sparse : LargestCommonSubgraphInstance :=
  (1000000, [(0, 1), (1, 2)], 1000000, [(4, 3)], 1)

private abbrev witness : Certificate := ([(0, 1)], [(0, 3), (1, 4)])

private theorem accepts : check (sparse, witness) = true := by decide

example : largestCommonSubgraphDec (bitEncode sparse) = true := by
  simp only [largestCommonSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact sound (T := witness) (by simpa only [check, decide_eq_true_eq] using accepts)

-- Both selected edges could map to the only target edge if we allowed `0` and `2` to coincide.
example : ¬ Accept sparse ([(0, 1), (1, 2)], [(0, 3), (1, 4), (2, 3)]) := by
  simp [Accept, sparse, Consistent]

example : ¬ Accept sparse ([(0, 1), (0, 1)], witness.2) := by
  simp [Accept, Valid]

example : ¬ Accept (3, [(0, 1)], 5, [(4, 3)], 1) witness := by
  simp [Accept]

example : ¬ Accept (5, [(0, 1)], 5, [(4, 3)], 2) witness := by
  simp [Accept]

-- Malformed graphs, zero thresholds and undecodable inputs must be rejected.
example : largestCommonSubgraphDec (bitEncode
    ((5, [(0, 1), (1, 0)], 5, [(4, 3)], 1) : LargestCommonSubgraphInstance)) = false := by
  simp [largestCommonSubgraphDec, WellFormed]

example : largestCommonSubgraphDec (bitEncode
    ((5, [(0, 1)], 5, [(4, 3)], 0) : LargestCommonSubgraphInstance)) = false := by
  simp [largestCommonSubgraphDec, WellFormed]

-- The shared verifier decodes the packed pair and returns false on failure.
example (w : List Bool) : (bitDecode (delimit [] ++ w)).elim false check = false := rfl

open Cslib.Complexity.PolynomialEncoding.FrameLoop in
example (x : List Bool) : (bitDecode (delimit x ++ [])).elim false check = false := by
  have hw : bitDecode (α := Certificate) [] = none := rfl
  cases h : bitDecode (α := LargestCommonSubgraphInstance × Certificate) (delimit x ++ []) with
  | none => rfl
  | some p =>
    have := (decode_pair_fields h).2
    rw [afterFrame_delimit, hw] at this
    contradiction

end CSLibExtTest.Complexity.NPComplete.LargestCommonSubgraphMemNP
