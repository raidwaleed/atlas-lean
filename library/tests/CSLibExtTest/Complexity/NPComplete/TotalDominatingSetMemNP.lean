/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TotalDominatingSetMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet

open MetaMathlibExt.BitstringEncoding

example : totalDominatingSetDec ∈ Cslib.Complexity.NP := totalDominatingSet_mem_NP

private def accepts (i : TotalDominatingSetInstance) (D : List ℕ) : Bool :=
  decide (Accept i D)

example : accepts (0, [], 0) [] = true := by decide

-- At the exact endpoint bound both ends of the single edge are necessary.
example : accepts (2, [(1, 0)], 2) [0, 1] = true := by decide
example : accepts (2, [(1, 0)], 2) [0] = false := by decide
example : accepts (2, [(1, 0)], 1) [0, 1] = false := by decide

-- The endpoint count alone misses the isolated vertex 2.
example : accepts (4, [(0, 1), (1, 3)], 2) [0, 1] = false := by decide
example : accepts (1048576, [(0, 1)], 1048576) [0, 1] = false := by decide

-- Reversing an edge cannot conceal a duplicate.
example : accepts (2, [(0, 1), (1, 0)], 2) [0, 1] = false := by decide

-- Truncated frames decode neither as an instance nor as a certificate.
example : bitDecode (α := TotalDominatingSetInstance) [true] = none := by decide
example : bitDecode (α := List ℕ) [true] = none := by decide
example : totalDominatingSetDec [true] = false := by
  simp [totalDominatingSetDec, show bitDecode (α := TotalDominatingSetInstance) [true] = none by
    decide]

end MetaMathlibExt.Complexity.NPComplete.TotalDominatingSet
