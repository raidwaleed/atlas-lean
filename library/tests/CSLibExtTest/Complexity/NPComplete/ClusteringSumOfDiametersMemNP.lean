/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ClusteringSumOfDiametersMemNP

/-!
# Tests for CLUSTERING with a bound on the sum of diameters

The two pairs in the four-point example have respective diameters two and three.
The proposed partition meets the budget five but not the budget four, even though each
individual diameter is less than four.
-/

namespace CSLibExtTest.Complexity.NPComplete.ClusteringSumOfDiametersMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Clustering (ClusteringInstance)
open MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters

private def pairs (b : ℕ) : ClusteringInstance :=
  ([[0, 2, 9, 9], [2, 0, 9, 9], [9, 9, 0, 3], [9, 9, 3, 0]], 2, b)

example : diameter (pairs 5) ∅ = 0 := by decide

example : diameter (pairs 5) {⟨2, by decide⟩, ⟨3, by decide⟩} = 3 := by decide

example : Valid (pairs 5) [0, 0, 1, 1] [2, 3] := by decide

example : clusteringSumOfDiametersDec (bitEncode (pairs 5)) = true := by
  simpa only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_true_eq] using
    Valid.sound (l := [0, 0, 1, 1]) (d := [2, 3]) (by decide)

-- Part of the budget may remain unused.
example : Valid (pairs 6) [0, 0, 1, 1] [2, 3] := by decide

-- Spending five cannot pass the sum check against a budget of four.
example : ¬ Valid (pairs 4) [0, 0, 1, 1] [2, 3] := by decide

-- Lowering one bound to meet the budget fails the within-cluster test.
example : ¬ Valid (pairs 4) [0, 0, 1, 1] [2, 2] := by decide

-- The last point needs an entry of its own in the list of labels.
example : ¬ Valid (pairs 5) [1, 1, 0] [3, 2] := by decide

-- Every label must occur, even if the bounds suffice.
example : ¬ Valid (pairs 9) [0, 0, 0, 0] [9, 0] := by decide

-- A spare label is forbidden even if the diameter bound would suffice.
example : clusteringSumOfDiametersDec (bitEncode (([[0]], 2, 5) : ClusteringInstance)) = false := by
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, c, hc, _⟩
  have h := Fintype.card_le_of_surjective c hc
  simp at h

example : clusteringSumOfDiametersDec (bitEncode (([[0, 1], [2, 0]], 2, 5) :
    ClusteringInstance)) = false := by
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨h, _⟩
  exact absurd (h.2.1 0 (by decide) 1 (by decide)) (by decide)

example : clusteringSumOfDiametersDec [true] = false := rfl

example : clusteringSumOfDiametersDec ∈ Cslib.Complexity.NP := clusteringSumOfDiameters_mem_NP

end CSLibExtTest.Complexity.NPComplete.ClusteringSumOfDiametersMemNP
