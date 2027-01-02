/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3FreeMemNP

/-! # Tests for the complement certificate and the induced-copy check -/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free

example : independentDominatingSetTwoP3FreeDec ∈ Cslib.Complexity.NP :=
  independentDominatingSetTwoP3Free_mem_NP

-- Even an exponentially large edgeless graph has an empty list of omissions.
example : check (2 ^ 100, [], 2 ^ 100) [] := by decide

-- One edge, with its second endpoint omitted.
example : check (2, [(0, 1)], 1) [1] := by decide

-- Counting an omitted vertex twice would artificially reduce the size of the set.
example : ¬ check (3, [(0, 1)], 1) [1, 1] := by decide

-- The two components themselves witness the forbidden induced subgraph.
example (L : List ℕ) : ¬ check (6, [(0, 1), (1, 2), (3, 4), (4, 5)], 2) L :=
  fun h => h.2.1 (by unfold HasCopy; decide)

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSetTwoP3Free
