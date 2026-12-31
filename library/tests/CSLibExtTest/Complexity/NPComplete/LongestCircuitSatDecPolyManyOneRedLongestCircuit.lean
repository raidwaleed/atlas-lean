/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LongestCircuitNPComplete

/-!
# LONGEST CIRCUIT reduction tests

* Check the exported NP-completeness theorem.
* Reject the empty string.
* Reject a zero bound on the empty graph.
* Read a unit edge in the opposite orientation to the one listed.
* The single vertex of a graph without edges cannot support a cycle at threshold one.
* A single edge on two vertices cannot make a simple cycle, even with a large weight.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestCircuit

open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.NPComplete longestCircuitDec := longestCircuit_npComplete

example : longestCircuitDec [] = false := by
  simp [longestCircuitDec, show bitDecode (α := LongestCircuitInstance) [] = none from rfl]

example : longestCircuitDec (bitEncode ((0, [], 0) : LongestCircuitInstance)) = false := by
  simp [longestCircuitDec, WellFormed]

example : edgeLength (2, [(0, 1, 1)], 2) s(1, 0) = 1 := by decide

example : ¬ LongestCircuitFeasible (1, [], 1) := by
  rintro ⟨v, p, hc, _⟩
  have h : p.length ≤ 1 := by simpa using hc.length_le_natCard
  exact absurd (hc.three_le_length.trans h) (by decide)

example : ¬ LongestCircuitFeasible (2, [(1, 0, 99)], 2) := by
  rintro ⟨v, p, hc, _⟩
  have h : p.length ≤ 2 := by simpa using hc.length_le_natCard
  exact absurd (hc.three_le_length.trans h) (by decide)

end MetaMathlibExt.Complexity.NPComplete.LongestCircuit
