/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DominatingSetBipartiteMemNP

/-! # Tests of the bipartite domination verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite

example : dominatingSetBipartiteDec ∈ Cslib.Complexity.NP := dominatingSetBipartite_mem_NP

-- The centre dominates both leaves, with opposite edge orientations.
example : Check (3, [(0, 1), (1, 2)], 1) ([(0, 1), (1, 0)], 1, [0, 2]) := by decide

-- Even when the count is right and every entry has a neighbour, a repeated omission fails.
example : ¬ Check (3, [(0, 1), (1, 2)], 1) ([(0, 1), (1, 0)], 1, [0, 0]) := by decide

-- Neither vertex of the only edge can dominate the omitted isolated vertex.
example : ¬ Check (3, [(0, 1)], 2) ([(0, 1)], 2, [2]) := by decide

-- The endpoints cannot be given the same colour.
example : ¬ Check (2, [(0, 1)], 1) ([(0, 0)], 1, [1]) := by decide

-- The two occurrences of the centre must agree, even if each edge has distinct colours.
example : ¬ Check (3, [(0, 1), (1, 2)], 1) ([(0, 1), (0, 1)], 1, [0, 2]) := by decide

-- Only isolated vertices: the certificate lists none, but must count all of them.
example : Check (1024, [], 1024) ([], 1024, []) := by decide

example : ¬ Check (3, [], 2) ([], 2, []) := by decide

example : dominatingSetBipartiteDec [true] = false := by
  have h : BitstringEncoding.bitDecode (α := DominatingSet.DominatingSetInstance) [true] =
      none := rfl
  simp [dominatingSetBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite
