/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowMemNP

/-!
# Sparse certificates for undirected two-commodity integral flow

The path has a large number of isolated vertices. The commodities travel in opposite
orientations and the first flow splits one arc across two records.
-/

namespace CSLibExtTest.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowMemNP

open MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow
open MetaMathlibExt.BitstringEncoding

private abbrev path (c : ℕ) : UndirectedTwoCommodityIntegralFlowInstance :=
  (2 ^ 40, [(1, 0, 3), (1, 2, c)], (0, 2, 2), (2, 0, 1))

private abbrev forward : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (0, 1, 1), (1, 2, 2)]
private abbrev backward : List (ℕ × ℕ × ℕ) := [(2, 1, 1), (1, 0, 1)]

private theorem pathAccepts : check (path 3, forward, backward) = true := by decide

-- Unlike flow records, input edges cannot repeat, even with a different capacity or orientation.
example : check ((2 ^ 40, (1, 0, 4) :: (path 3).2.1, (path 3).2.2), forward, backward) =
    false := by decide

example : check ((2 ^ 40, (0, 1, 3) :: (path 3).2.1, (path 3).2.2), forward, backward) =
    false := by decide

-- Each commodity fits on its own, but the second edge is over capacity.
example : check (path 2, forward, backward) = false := by decide

-- The first flow delivers two units but creates one unit at the intermediate vertex.
example : check (path 3, [(0, 1, 1), (1, 2, 2)], backward) = false := by decide

-- A direct shortcut from 0 to 2 has no supporting edge.
example : check (path 3, [(0, 2, 2)], backward) = false := by decide

-- The membership theorem supplies short witnesses even for a sparse graph with many vertices.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (path 3)).length ∧
      R (bitEncode (path 3), w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ R ([true], w) = true := by
  obtain ⟨p, R, hR, h⟩ := undirectedTwoCommodityIntegralFlow_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, ?_⟩
  · have ha : Accepts (path 3) (forward, backward) := by simpa [check] using pathAccepts
    simpa [undirectedTwoCommodityIntegralFlowDec] using sound ha
  · exact fun hw => Bool.false_ne_true ((h [true]).mpr hw)

end CSLibExtTest.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowMemNP
