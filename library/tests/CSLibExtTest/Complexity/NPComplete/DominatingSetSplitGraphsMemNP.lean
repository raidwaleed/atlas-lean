/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsMemNP

/-! # Sparse certificates for domination in split graphs -/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetSplitGraphsMemNP

open MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs

example : dominatingSetSplitGraphsDec ∈ Cslib.Complexity.NP := dominatingSetSplitGraphs_mem_NP

-- The two leaves point to the centre. Vertex 3 is isolated and costs one more unit.
private def star : Certificate := ([0], [(1, 0), (2, 0)])

example : check (4, [(0, 1), (2, 0)], 2) star = true := by decide

example : check (4, [(0, 1), (2, 0)], 1) star = false := by decide

-- Two distinct arcs with the same source cannot account for two dominated vertices.
example : check (3, [(0, 1), (0, 2)], 1) ([0], [(0, 1), (0, 2)]) = false := by decide

-- Nor can two copies of the same arc.
example : check (3, [(0, 1)], 1) ([0], [(1, 0), (1, 0)]) = false := by decide

-- The listed vertices meet every edge but do not form a clique.
example : check (3, [(0, 1), (2, 0)], 1) ([1, 2], star.2) = false := by decide

-- No edges: at the full budget the same empty lists work for every positive vertex count.
example (n : ℕ) (hn : 0 < n) : check (n, [], n) ([], []) = true := by
  simp only [check, decide_eq_true_eq]
  delta MetaMathlibExt.Complexity.NPComplete.DominatingSet.WellFormed
  simp [StructureOK, hn]

-- An arc ending at another source does not certify domination by a selected vertex.
example : check (3, [(0, 1), (1, 2)], 1) ([1], [(0, 1), (1, 2)]) = false := by decide

-- Even at full budget the input cannot have reversed duplicates or out-of-range endpoints.
example : check (2, [(0, 1), (1, 0)], 2) ([0], []) = false := by decide

example : check (2, [(0, 2)], 2) ([0], []) = false := by decide

example : dominatingSetSplitGraphsDec [true] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.DominatingSetSplitGraphsMemNP
