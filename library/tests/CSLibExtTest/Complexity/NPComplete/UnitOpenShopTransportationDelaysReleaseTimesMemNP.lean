/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesMemNP

/-! # Tests for the unit open-shop verifier with release dates and delays -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes

open MetaMathlibExt.BitstringEncoding

example : unitOpenShopTransportationDelaysReleaseTimesDec ∈ Cslib.Complexity.NP :=
  unitOpenShopTransportationDelaysReleaseTimes_mem_NP

-- Both jobs have the same data. They start on opposite machines at release time 1,
-- swap after one unit of transport, and each completes at time 4.
private def schedule : List (ℕ × ℕ) := [(1, 3), (3, 1)]

example : check (([(1, 1), (1, 1)], 8), schedule) = true := by decide
example : check (([(1, 1), (1, 1)], 7), schedule) = false := by decide
example : check (([(2, 1), (1, 1)], 8), schedule) = false := by decide
example : check (([(1, 1), (1, 2)], 8), schedule) = false := by decide

-- A surplus or a missing pair of start times is rejected.
example : check (([(1, 1)], 8), schedule) = false := by decide
example : check (([(1, 1), (1, 1), (1, 1)], 8), schedule) = false := by decide

-- Only one machine has a conflict, or both have.
example : check (([(1, 1), (1, 1)], 9), [(1, 3), (1, 4)]) = false := by decide
example : check (([(1, 1), (1, 1)], 9), [(3, 1), (4, 1)]) = false := by decide
example : check (([(1, 1), (1, 1)], 8), [(1, 3), (1, 3)]) = false := by decide

example : check (([], 0), []) = true := by decide

-- A bit string that decodes to no instance is a no-instance.
example : unitOpenShopTransportationDelaysReleaseTimesDec [true] = false := by
  have h : bitDecode (α := Instance) [true] = none := by decide
  simp [unitOpenShopTransportationDelaysReleaseTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes
