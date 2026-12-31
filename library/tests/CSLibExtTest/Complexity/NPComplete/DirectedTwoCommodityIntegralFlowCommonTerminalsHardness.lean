/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsHardness
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsNPComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to DIRECTED TWO-COMMODITY INTEGRAL FLOW with common terminals

A single polynomial-time many-one reduction from SAT has the following outcomes.

* The encoding of two unit clauses on one variable maps to a yes-instance exactly when the two
  clauses have the same polarity.
* The bit string `[true]`, which does not encode a formula, maps to a no-instance.

Three more examples compute the map from DIRECTED TWO-COMMODITY INTEGRAL FLOW.

* One arc of capacity `1`, the only arc from `0` to `1`, with both commodities requiring one unit
  from `0` to `1`: the new instance has `8` vertices and `9` arcs, the new arcs have capacity `3`,
  and four arcs are restricted.
* The same instance with the first commodity from `0` to `0` maps to the fallback instance.
* The same instance with first requirement `0`, which is not well formed, maps to the fallback
  instance.

The last example states that the problem is NP-complete.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsHardness

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals

/-- One polynomial-time map preserves the decision on every bit string and has the outcomes listed
above. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = directedTwoCommodityIntegralFlowCommonTerminalsDec (f x)) ∧
    (∀ (n : ℕ) (a b : Bool),
      directedTwoCommodityIntegralFlowCommonTerminalsDec (f (encodeCNF [[(n, a)], [(n, b)]])) =
        true ↔ a = b) ∧
    directedTwoCommodityIntegralFlowCommonTerminalsDec (f [true]) = false := by
  obtain ⟨f, htime, hdec⟩ := satDec_polyManyOneRed_directedTwoCommodityIntegralFlowCommonTerminals
  refine ⟨f, htime, hdec, fun n a b => ?_, ?_⟩
  · rw [← hdec, satDec_encodeCNF]
    constructor
    · rintro ⟨v, hv⟩
      have ha : v n = a := by simpa using hv [(n, a)] (by simp)
      have hb : v n = b := by simpa using hv [(n, b)] (by simp)
      exact ha.symm.trans hb
    · rintro rfl
      exact ⟨fun _ => a, by simp⟩
  · rw [← hdec]
    exact satDec_of_decodeCNF_eq_none rfl

/-- The image of a one-arc instance with both terminal pairs `(0, 1)`. -/
example : convert (2, [(0, 1, 1)], (0, 1, 1), (0, 1, 1)) =
    ((8, [(0, 1, 1), (2, 4, 3), (4, 0, 3), (2, 5, 3), (5, 0, 3), (1, 6, 3), (6, 3, 3), (1, 7, 3),
      (7, 3, 3)], (2, 3, 1), (2, 3, 1)), [(2, 4, 1), (2, 5, 2), (6, 3, 1), (7, 3, 2)]) := by
  rfl

/-- A commodity with equal source and sink. -/
example : convert (2, [(0, 1, 1)], (0, 0, 1), (0, 1, 1)) = ((0, [], (0, 0, 0), (0, 0, 0)), []) := by
  rfl

/-- A first requirement `0`. -/
example : convert (2, [(0, 1, 1)], (0, 1, 0), (0, 1, 1)) = ((0, [], (0, 0, 0), (0, 0, 0)), []) := by
  rfl

/-- DIRECTED TWO-COMMODITY INTEGRAL FLOW with common terminals and restricted arcs is NP-complete.
-/
example : Cslib.Complexity.NPComplete directedTwoCommodityIntegralFlowCommonTerminalsDec :=
  directedTwoCommodityIntegralFlowCommonTerminals_npComplete

end CSLibExtTest.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsHardness
