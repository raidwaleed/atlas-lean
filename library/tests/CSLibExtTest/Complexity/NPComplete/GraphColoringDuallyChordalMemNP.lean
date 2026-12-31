/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalMemNP
meta import all CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalMemNP
meta import MathlibExt.Computability.BinaryNatEncoding
meta import MathlibExt.Computability.Complexity

/-!
# Tests for membership in NP of GRAPH K-COLORABILITY on dually chordal graphs

Checks the public membership theorem and runs the check on decoded instances and
certificates directly on concrete accepting and rejecting certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphColoringDuallyChordalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring
open MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal
open MetaMathlibExt.Complexity.NPComplete.DuallyChordalRaw (joined_iff orderingOK_iff)

-- The public theorem has the expected signature.
example : graphColoringDuallyChordalDec ∈ Cslib.Complexity.NP :=
  graphColoringDuallyChordal_mem_NP

-- Accepting: 1 vertex, no edges, `K = 1`.
private def singleVertInst : GraphColoringInstance := (1, [], 1)
private def emptyCert : Cert := ([], [])

example : check (singleVertInst, emptyCert) = true := by
  rw [check_iff]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, ?_⟩
  simp [singleVertInst, emptyCert, orderingOK_iff, joined_iff]

-- Accepting: edgeless graph with isolated vertices (`n = 5`, `es = []`, `K = 2`).
private def isoInst : GraphColoringInstance := (5, [], 2)

example : check (isoInst, emptyCert) = true := by
  rw [check_iff]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, ?_⟩
  simp [isoInst, emptyCert, orderingOK_iff, joined_iff]

-- Accepting: single edge `(0, 1)` on `n = 3` vertices (isolated vertex `2`), `K = 2`.
private def edgeIsoInst : GraphColoringInstance := (3, [(0, 1)], 2)
private def edgeIsoCert : Cert := ([0, 1], [(0, 0, 1, 1), (1, 1, 1, 1)])

example : check (edgeIsoInst, edgeIsoCert) = true := by
  rw [check_iff]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, ?_⟩
  simp [edgeIsoInst, edgeIsoCert, orderingOK_iff, joined_iff]

-- Accepting: triangle `K_3` with `K = 3` (vertex `2` is universal, hence maximum neighbour).
private def triInst : GraphColoringInstance := (3, [(0, 1), (0, 2), (1, 2)], 3)
private def triCert : Cert := ([0, 1, 2], [(0, 0, 2, 2), (1, 1, 2, 2), (2, 2, 2, 2)])

example : check (triInst, triCert) = true := by
  rw [check_iff]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, ?_⟩
  simp [triInst, triCert, orderingOK_iff, joined_iff]

-- The colors are listed in the order of the rows: vertex `1` comes first here.
example : (colorOf ([5, 7], [(0, 1, 1, 0), (1, 0, 1, 0)]) 0,
    colorOf ([5, 7], [(0, 1, 1, 0), (1, 0, 1, 0)]) 1) = (7, 5) := by
  decide

-- Rejecting: `K = 0` violates `0 < K`.
example : check ((2, [], 0), emptyCert) = false := by
  decide

-- Rejecting: `K > n` (`K = 3` on `n = 2` vertices) violates `K ≤ n`.
example : check ((2, [], 3), emptyCert) = false := by
  decide

-- Rejecting: invalid coloring assigning equal colors `0, 0` to adjacent endpoints.
example : check (edgeIsoInst, ([0, 0], [(0, 0, 1, 1), (1, 1, 1, 1)])) = false := by
  decide

-- Rejecting: color `2` out of range for `K = 2`.
example : check (edgeIsoInst, ([0, 2], [(0, 0, 1, 1), (1, 1, 1, 1)])) = false := by
  decide

-- Rejecting: missing edge endpoint in the maximum neighbourhood ordering rows. The colors pass:
-- `colorOf` gives the missing vertex `1` the color `0`.
example : check (edgeIsoInst, ([1], [(0, 0, 0, 0)])) = false := by
  rw [Bool.eq_false_iff, ne_eq, edgeIsoInst, check_iff]
  rintro ⟨_, _, _, hord⟩
  simp [orderingOK_iff, joined_iff] at hord

-- Rejecting: invalid maximum neighbourhood ordering on a 4-cycle `C_4` (not dually chordal).
private def c4Inst : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2)
private def c4BadCert : Cert :=
  ([0, 1, 0, 1], [(0, 0, 1, 1), (1, 1, 2, 2), (2, 2, 3, 3), (3, 3, 3, 3)])

example : check (c4Inst, c4BadCert) = false := by
  rw [Bool.eq_false_iff, ne_eq, c4Inst, check_iff]
  rintro ⟨_, _, _, hord⟩
  simp [c4BadCert, orderingOK_iff, joined_iff] at hord

-- Rejecting: duplicate edge `[(0, 1), (0, 1)]` in `es`.
example : check ((2, [(0, 1), (0, 1)], 2), ([0, 1], [(0, 0, 1, 1), (1, 1, 1, 1)])) = false := by
  decide

-- Rejecting: self-loop `[(0, 0)]` in `es`.
example : check ((2, [(0, 0)], 2), ([0], [(0, 0, 0, 0)])) = false := by
  decide

-- The malformed bit string `[true]` does not decode, so it is a no-instance.
example : graphColoringDuallyChordalDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := by decide
  simp [graphColoringDuallyChordalDec, h]

-- Direct compiled evaluations of the check on the four accepting certificates and on concrete
-- rejecting certificates (including the non-dually-chordal `C_4`).
#guard check ((1, [], 1), ([], [])) = true
#guard check ((5, [], 2), ([], [])) = true
#guard check ((3, [(0, 1)], 2), ([0, 1], [(0, 0, 1, 1), (1, 1, 1, 1)])) = true
#guard check ((3, [(0, 1), (0, 2), (1, 2)], 3),
    ([0, 1, 2], [(0, 0, 2, 2), (1, 1, 2, 2), (2, 2, 2, 2)])) = true
#guard check ((3, [(0, 1)], 2), ([1], [(0, 0, 0, 0)])) = false
#guard check ((4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2),
    ([0, 1, 0, 1], [(0, 0, 1, 1), (1, 1, 2, 2), (2, 2, 3, 3), (3, 3, 3, 3)])) = false

end CSLibExtTest.Complexity.NPComplete.GraphColoringDuallyChordalMemNP
