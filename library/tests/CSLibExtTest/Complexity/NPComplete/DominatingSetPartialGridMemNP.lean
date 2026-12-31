/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetPartialGridMemNP

/-! Tests for the sparse partial-grid certificate. -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid

open MetaMathlibExt.BitstringEncoding

example : dominatingSetPartialGridDec ∈ Cslib.Complexity.NP := dominatingSetPartialGrid_mem_NP

-- Neither the grid table nor the list of omissions needs an entry for any isolated vertex.
example : Accept ((2 ^ 40, [], 2 ^ 40), [], []) := by
  simp [Accept, DominatingSet.WellFormed, Omitted, Drawing]

-- Vertex 1 is omitted and dominated by 0. Vertex 2 is isolated and not drawn.
example : dominatingSetPartialGridDec
    (bitEncode ((3, [(0, 1)], 2) : DominatingSet.DominatingSetInstance)) = true := by
  simp only [dominatingSetPartialGridDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply sound (c := ([1], [(0, 0, 0), (1, 0, 1)]))
  simp [Accept, DominatingSet.WellFormed, Omitted, Drawing, UnitStep]

-- A repeated input edge is rejected.
example : ¬ Accept ((2, [(0, 1), (0, 1)], 1), [1], [(0, 0, 0), (1, 0, 1)]) := by
  simp [Accept, DominatingSet.WellFormed]

-- Two omitted endpoints cannot serve as each other's dominators.
example : ¬ Omitted (3, [(0, 1)], 1) [0, 1] := by
  unfold Omitted
  decide

-- A repeated omission does not count twice.
example : ¬ Omitted (3, [(0, 1)], 1) [1, 1] := by
  unfold Omitted
  decide

example : ¬ Drawing [(0, 1)] [(0, 0, 0), (1, 1, 1)] := by
  unfold Drawing UnitStep
  decide

-- An extra unit contact between nonadjacent vertices is allowed.
example : Drawing [(0, 1), (1, 2), (2, 3)]
    [(0, 0, 0), (1, 0, 1), (2, 1, 1), (3, 1, 0)] := by
  unfold Drawing UnitStep
  decide

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
