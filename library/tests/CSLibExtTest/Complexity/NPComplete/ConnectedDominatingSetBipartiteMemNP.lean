/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ConnectedDominatingSetBipartiteMemNP

/-! # Tests for the bipartite connected dominating set verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite

example : connectedDominatingSetBipartiteDec ∈ Cslib.Complexity.NP :=
  connectedDominatingSetBipartite_mem_NP

-- The isolated singleton needs no input edges.
private def singletonProof : Certificate := ([0], 0, [(0, 0)])

example : Check (1, [], 1) singletonProof := by decide
example : ¬ Check (1, [], 0) singletonProof := by decide

-- On the path 0–1–2 the middle vertex alone suffices. The endpoints together dominate but
-- do not induce a connected graph. A non-root vertex cannot cite a parent of equal rank.
private def pathTest (r : ℕ) (R : Rows) (C : List ℕ := [0, 1, 0]) : Bool :=
  decide (Check (3, [(0, 1), (1, 2)], 2) (C, r, R))

example : pathTest 1 [(1, 0)] = true := by decide
example : pathTest 0 [(0, 0), (2, 1)] = false := by decide
example : pathTest 1 [(1, 0), (0, 0)] = false := by decide
example : pathTest 1 [(1, 0), (0, 1)] = true := by decide

-- Vertex 0 does not dominate vertex 2, and a list of only two colours cannot hide this.
example : pathTest 0 [(0, 0)] = false := by decide
example : pathTest 0 [(0, 0)] [0, 1] = false := by decide

-- An otherwise valid choice of a single vertex cannot rescue a triangle: the last edge joins two
-- vertices of colour zero.
example : ¬ Check (3, [(0, 1), (1, 2), (2, 0)], 1) ([0, 1, 0], 0, [(0, 0)]) := by decide

end MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSetBipartite
