/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorOpenShopSchedulingMemNP

/-! # Three-processor open-shop certificate tests -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOpenShopScheduling

open OpenShopScheduling

example : threeProcessorOpenShopSchedulingDec ∈ Cslib.Complexity.NP :=
  threeProcessorOpenShopScheduling_mem_NP

example : threeProcessorOpenShopSchedulingDec [true] = false := by rfl

-- No jobs require no start times, but the deadline must still be positive.
example : check ((3, [], 1), []) = true := by decide
example : check ((3, [], 0), []) = false := by decide
example : check ((2, [], 1), []) = false := by decide

-- An empty interval inside another task of the same job does not conflict with it.
example : check ((3, [[2, 0, 1]], 3), [(0, [(0, 2), (1, 1), (2, 3)])]) = true := by decide

-- Distinct jobs must still start at different times on each processor.
private def zeros : List Slot := [(0, 0), (0, 0), (0, 0)]
private def twins : OpenShopSchedulingInstance := (3, [[0, 0, 0], [0, 0, 0]], 1)

example : check (twins, [(0, zeros), (1, zeros)]) = false := by decide

-- Giving both rows the same tag cannot evade the comparison.
example : check (twins, [(0, zeros), (0, zeros)]) = false := by decide

-- The zip must not silently discard a job with no matching row.
example : check (twins, [(0, zeros)]) = false := by decide

example : check (twins, [(0, zeros), (1, [(1, 1), (1, 1), (1, 1)])]) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOpenShopScheduling
