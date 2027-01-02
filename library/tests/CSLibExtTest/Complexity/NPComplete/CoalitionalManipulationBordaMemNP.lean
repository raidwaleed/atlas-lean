/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CoalitionalManipulationBordaMemNP

namespace MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda

open MetaMathlibExt.BitstringEncoding

example : coalitionalManipulationBordaDec ∈ Cslib.Complexity.NP :=
  coalitionalManipulationBorda_mem_NP

-- The two ballots give scores 2, 3 and 4, so the preferred candidate 2 wins.
example : check (([([0, 1, 2], 1)], [2], 2), [[2, 1, 0]]) = true := by decide

-- A tie is not enough.
example : check (([([0, 1, 2], 1)], [1], 2), [[2, 1, 0]]) = false := by decide

-- Even an otherwise winning certificate must have exactly one ballot for each weight.
example : check (([([2, 1, 0], 1)], [2], 2), []) = false := by decide

example : check (([], [2], 2), [[2, 1, 0], [2, 1, 0]]) = false := by decide

-- Even an otherwise winning certificate must contain a permutation for each voter.
example : check (([], [2], 2), [[2, 2, 0]]) = false := by decide

-- The preferred candidate must be one of the three, and the votes of the instance must be
-- permutations.
example : check (([], [2], 3), [[2, 1, 0]]) = false := by decide

example : check (([([2, 2, 0], 1)], [2], 2), [[2, 1, 0]]) = false := by decide

-- The empty bit string does not decode as an instance.
example : coalitionalManipulationBordaDec [] = false := by
  have h : bitDecode (α := CoalitionalManipulationInstance) [] = none := rfl
  simp [coalitionalManipulationBordaDec, h]

end MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda
