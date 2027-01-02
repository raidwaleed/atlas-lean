/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DeliveryVanRoutingMemNP

namespace MetaMathlibExt.Complexity.NPComplete.DeliveryVanRouting

example : deliveryVanRoutingDec ∈ Cslib.Complexity.NP := deliveryVanRouting_mem_NP

private def outArc : Arc := (0, 1, 1, 3)
private def backArc : Arc := (1, 0, 2, 0)

-- The route need not be in input order. The prefix weights are -2 and 0.
example : check (2, [backArc, outArc], 0) [outArc, backArc] = true := by decide +kernel

-- Reversing the cycle and changing the start preserves the total but not the prefix test.
example : check (2, [backArc, outArc], 1) [backArc, outArc] = false := by decide +kernel

-- A forged weight cannot create extra slack.
example : check (2, [outArc, backArc], 0) [(0, 1, 1, 4), backArc] = false := by decide +kernel

-- Even a walk with the correct weights must return to the start.
example : check (2, [outArc], 0) [outArc] = false := by decide +kernel

-- Repeating a balanced cycle violates uniqueness of the endpoint pairs.
example : check (2, [outArc, backArc, outArc, backArc], 0) [outArc, backArc, outArc, backArc] =
    false := by decide +kernel

-- The certificate must use each arc exactly once.
example : check (2, [outArc, backArc], 0) [outArc, backArc, outArc, backArc] = false := by
  decide +kernel

example : check (2, [], 0) [] = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.DeliveryVanRouting
