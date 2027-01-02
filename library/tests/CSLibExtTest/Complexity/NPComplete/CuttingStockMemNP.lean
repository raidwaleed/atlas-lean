/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CuttingStockMemNP

namespace MetaMathlibExt.Complexity.NPComplete.CuttingStock

example : cuttingStockDec ∈ Cslib.Complexity.NP := cuttingStock_mem_NP

private def stock : CuttingStockInstance := ([((1, 2), 5), ((1, 3), 1)], 3)

-- Two full bins followed by one with both types.
private def plan : Cert := [(2, [2, 0]), (1, [1, 1])]

example : check (stock, plan) = true := by decide

-- The same bin totals, but the first pattern leaves too few items for the second.
example : check (([((1, 2), 4), ((1, 3), 1)], 3), plan) = false := by decide

-- Exact demands and bin count do not suffice when one bin exceeds capacity.
example : check (([((2, 3), 2)], 1), [(1, [2])]) = false := by decide

-- An empty set of types with no bins needs no positive multiplicity.
example : check (([], 0), []) = true := by decide

-- A zero denominator is invalid even when its demand vanishes.
example : check (([((0, 0), 0)], 0), []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.CuttingStock
