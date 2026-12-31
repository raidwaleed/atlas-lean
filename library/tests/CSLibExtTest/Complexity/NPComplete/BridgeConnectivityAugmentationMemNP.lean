/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BridgeConnectivityAugmentationMemNP

/-! # Tests for the bridge-connectivity augmentation certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.BridgeConnectivityAugmentation

open MetaMathlibExt.BitstringEncoding

-- The singleton needs no new edges or positive ranks, and its diagonal weight is irrelevant.
example : check ((1, [], [[17]], 1), [], [[]]) = true := by decide

-- Reversing the only edge does not preserve it when the original is deleted.
example : joined ([(0, 1)] ++ [(1, 0)]) 0 1 1 0 = false := by decide

-- Closing the path `0 - 1 - 2` to a triangle. Each occurrence is charged, even for two
-- orientations of the same pair, so a budget of 6 is enough and a budget of 3 is not.
example : check ((3, [(0, 1), (1, 2)], [[0, 3, 3], [3, 0, 3], [3, 3, 0]], 6),
    [(0, 2), (2, 0)], [[0, 1, 1], [0, 2, 1], [0, 1, 2]]) = true := by decide

example : check ((3, [(0, 1), (1, 2)], [[0, 3, 3], [3, 0, 3], [3, 3, 0]], 3),
    [(0, 2), (2, 0)], [[0, 1, 1], [0, 2, 1], [0, 1, 2]]) = false := by decide

-- The distances in the triangle itself do not witness connectivity after a deletion at zero.
example : check ((3, [(0, 1), (1, 2)], [[0, 3, 3], [3, 0, 3], [3, 3, 0]], 6),
    [(0, 2), (2, 0)], [[0, 1, 1]]) = false := by decide

-- The same polynomial-time verifier works on a singleton and a truncated input.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode ((1, [], [[17]], 1) : Inst)).length ∧
      V (bitEncode ((1, [], [[17]], 1) : Inst), w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ V ([true], w) = true := by
  obtain ⟨p, V, hV, h⟩ := bridgeConnectivityAugmentation_mem_NP
  refine ⟨p, V, hV, (h _).mp ?_, fun hw => Bool.false_ne_true ((h [true]).mpr hw)⟩
  simp only [bridgeConnectivityAugmentationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [], by simp, by simp, ?_⟩
  exact SimpleGraph.IsEdgeConnected.of_subsingleton

end MetaMathlibExt.Complexity.NPComplete.BridgeConnectivityAugmentation
