/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoStageHybridFlowShopMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode delimit)

example : twoStageHybridFlowShopDec ∈ Cslib.Complexity.NP := twoStageHybridFlowShop_mem_NP

private def jobs : TwoStageHybridFlowShopInstance := ([(1, 1), (1, 1)], 3)
private def first : Row := ((1, 0), (0, 1), (1, 2))
private def second : Row := ((2, 1), (0, 1), (2, 3))

-- Equal jobs may overlap at stage one on different machines and touch at stage two.
example : check jobs [first, second] = true := by decide

-- Repeating an entire row cannot make two jobs look like the diagonal of the pair scan.
example : check jobs [first, first] = false := by decide

-- Separate tags do not excuse an overlap on either machine.
example : check jobs [first, ((2, 0), (0, 1), (2, 3))] = false := by decide
example : check jobs [first, ((2, 1), (0, 1), (1, 2))] = false := by decide

-- A fabricated completion time, a zero duration and a missing row all fail.
example : check jobs [first, ((2, 1), (0, 1), (2, 2))] = false := by decide
example : check ([(0, 1)], 2) [((1, 0), (1, 1), (1, 2))] = false := by decide
example : check jobs [first] = false := by decide

example : check ([], 0) [] = true := by decide

-- A lone `true` bit is an incomplete frame in either field.
example : bitDecode (α := TwoStageHybridFlowShopInstance × List Row)
    (delimit [true] ++ []) = none := by decide
example : bitDecode (α := TwoStageHybridFlowShopInstance × List Row)
    (delimit (bitEncode jobs) ++ [true]) = none := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop
