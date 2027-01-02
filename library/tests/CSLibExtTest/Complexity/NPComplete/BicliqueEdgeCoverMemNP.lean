/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverMemNP
meta import CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverMemNP
meta import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for the BICLIQUE EDGE COVER verifier

Decode raw bits and run the check on the decoded values, including distinct encodings of the same
edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.BicliqueEdgeCoverMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BicliqueEdgeCover

example : bicliqueEdgeCoverDec ∈ Cslib.Complexity.NP := bicliqueEdgeCover_mem_NP

-- Decode the instance and the certificate together, as in `mem_NP_of_polyRaw`, and check them.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BicliqueEdgeCoverInstance × Groups) (delimit q.1 ++ q.2)).elim false fun z =>
    decide (Check z.1 z.2)

private def diagonal (k : ℕ) : List Bool :=
  bitEncode ((2, 2, [(0, 0), (1, 1)], k) : BicliqueEdgeCoverInstance)

private def splitEdges := bitEncode ([[(0, 0)], [(1, 1)]] : Groups)

-- One group would require both missing cross edges; two groups need sufficient budget.
#guard !verify (diagonal 2, bitEncode ([[(0, 0), (1, 1)]] : Groups))
#guard verify (diagonal 2, splitEdges)
#guard !verify (diagonal 1, splitEdges)
#guard !verify (diagonal 2, bitEncode ([[(0, 0)]] : Groups))

-- The duplicate is not in the first frame, and its two occurrences are not adjacent.
#guard !verify (bitEncode ((2, 2, [(0, 0), (1, 1), (0, 1), (1, 1)], 2) :
  BicliqueEdgeCoverInstance), bitEncode ([[(0, 0), (0, 1)], [(1, 1)]] : Groups))

-- Zero groups cover the empty graph. An unterminated certificate frame is not an empty list.
private def emptyGraph := bitEncode ((0, 0, [], 0) : BicliqueEdgeCoverInstance)

#guard verify (emptyGraph, [])
#guard !verify (emptyGraph, [true])
#guard !verify ([true], [])

-- The right endpoint 2 is written noncanonically in the instance and canonically in the
-- certificate. It still matches, and listing the same pair both ways is still a duplicate.
private def withEdges (es : List Bool) : List Bool :=
  delimit (bitEncode 1) ++ delimit (bitEncode 3) ++ delimit es ++ bitEncode 1

private def oneEdge := delimit (delimit [] ++ [false])
private def witness := bitEncode ([[(0, 2)]] : Groups)

#guard verify (withEdges oneEdge, witness)
#guard !verify (withEdges (oneEdge ++ delimit (bitEncode (0, 2))), witness)

end CSLibExtTest.Complexity.NPComplete.BicliqueEdgeCoverMemNP
