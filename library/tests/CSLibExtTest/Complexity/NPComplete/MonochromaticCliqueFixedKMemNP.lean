/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MonochromaticCliqueFixedKMemNP
meta import MathlibExt.Computability.BinaryNatEncoding

/-! # Tests of the two-color clique verifier -/

namespace CSLibExtTest.Complexity.NPComplete.MonochromaticCliqueFixedKMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode delimit)
open MetaMathlibExt.Complexity.NPComplete.MonochromaticCliqueFixedK
open MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle (MonochromaticTriangleInstance)

example : monochromaticCliqueFixedKDec 4 ∈ Cslib.Complexity.NP :=
  monochromaticCliqueFixedK_mem_NP 4 le_rfl

-- Decode the instance and the certificate together, as in `mem_NP_of_polyRaw`, and run the check.
-- A failed decode rejects.
private def verify (k : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MonochromaticTriangleInstance × List (ℕ × ℕ)) (delimit q.1 ++ q.2)).elim false
    (check k)

-- Both solid colorings of K₄ fail. One red edge, even listed in reverse, breaks the blue K₄.
private def completeFour : MonochromaticTriangleInstance :=
  (4, [(0, 1), (2, 0), (0, 3), (1, 2), (3, 1), (2, 3)])

#guard !verify 4 (bitEncode completeFour, [])
#guard !verify 4 (bitEncode completeFour, bitEncode completeFour.2)
#guard verify 4 (bitEncode completeFour, bitEncode [(1, 0)])
#guard verify 4 (bitEncode ((3, [(0, 1), (1, 2), (2, 0)]) : MonochromaticTriangleInstance), [])

-- Isolated vertices need no certificate entries, even for a large binary vertex count.
#guard verify 4 (bitEncode ((2 ^ 40, [(7, 8)]) : MonochromaticTriangleInstance), [])
#guard verify 4 (bitEncode ((0, []) : MonochromaticTriangleInstance), [])

-- Reject reversed duplicates, loops, out-of-range endpoints and malformed bit strings.
#guard !verify 4 (bitEncode ((4, [(0, 1), (1, 0)]) : MonochromaticTriangleInstance), [])
#guard !verify 4 (bitEncode ((4, [(1, 1)]) : MonochromaticTriangleInstance), [])
#guard !verify 4 (bitEncode ((4, [(0, 4)]) : MonochromaticTriangleInstance), [])
#guard !verify 4 ([true], [])
#guard !verify 4 (bitEncode completeFour, [true])

end CSLibExtTest.Complexity.NPComplete.MonochromaticCliqueFixedKMemNP
