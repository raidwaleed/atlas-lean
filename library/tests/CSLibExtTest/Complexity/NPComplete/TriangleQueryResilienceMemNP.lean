/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TriangleQueryResilienceMemNP

/-!
# Tests for the triangle query verifier

Deleting the shared edge breaks both triangles. Deleting an edge of just one does not.
The tests also cover a zero budget, an initially false query and duplicate encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.TriangleQueryResilience

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience

private def shared (k : ℕ) : TriangleQueryResilienceInstance :=
  ([(0, 1)], [(1, 0), (1, 1)], [(0, 0), (1, 0)], k)

-- Run the decoded check on the same framed input as `mem_NP_of_polyRaw`.
private def verifyBits (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TriangleQueryResilienceInstance × Deletions) (delimit q.1 ++ q.2)).elim false
    check

private def removeR := bitEncode (([(0, 1)], [], []) : Deletions)

example : verifyBits (bitEncode (shared 1), removeR) = true := by decide +kernel

example : verifyBits (bitEncode (shared 0), removeR) = false := by decide +kernel

example : verifyBits (bitEncode (shared 1), bitEncode (([], [], [(1, 0)]) : Deletions)) =
    false := by decide +kernel

example : verifyBits (bitEncode (([], [], [], 1) : TriangleQueryResilienceInstance), removeR) =
    false := by decide +kernel

-- `[false]` and `[false, true]` both decode to 2, so these distinct frames repeat a tuple.
-- With only one of them, deleting the matching tuple of `S` is accepted.
private def withR (r : List Bool) : List Bool :=
  delimit r ++ bitEncode (([(0, 0)], [(0, 2)], 1) : Rows × Rows × ℕ)

private def removeS := bitEncode (([], [(0, 0)], []) : Deletions)

example : verifyBits (withR (delimit (delimit [false])), removeS) = true ∧
    verifyBits (withR (delimit (delimit [false, true])), removeS) = true ∧
    verifyBits (withR (delimit (delimit [false]) ++ delimit (delimit [false, true])), removeS) =
      false := by decide +kernel

example : triangleQueryResilienceDec (bitEncode (shared 1)) = true := by
  have h := sound (i := shared 1) (c := ([(0, 1)], [], [])) (by decide +kernel)
  simpa only [triangleQueryResilienceDec, bitDecode_bitEncode, decide_eq_true_eq] using h

end CSLibExtTest.Complexity.NPComplete.TriangleQueryResilience
