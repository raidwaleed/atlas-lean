/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysMemNP

/-! # Tests for the unit flow shop verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays

example : unitFlowShopTransportationDelaysDec ∈ Cslib.Complexity.NP :=
  unitFlowShopTransportationDelays_mem_NP

-- No jobs need no time, and a certificate may not list extra jobs.
example : check ([], 0) [] = true := by decide
example : check ([], 0) [(0, 1)] = false := by decide

-- Opposite orders on the machines, with the longer delay binding and no spare time.
example : check ([2, 0], 4) [(0, 3), (1, 2)] = true := by decide
example : check ([2, 0], 3) [(0, 3), (1, 2)] = false := by decide

-- The second start time must exceed the first by more than the delay, not by the delay alone.
example : check ([2], 4) [(0, 3)] = true := by decide
example : check ([2], 4) [(0, 2)] = false := by decide

-- A missing pair and a repeated pair fail, as do distinct pairs that clash on one machine.
example : check ([0, 0], 4) [(0, 1)] = false := by decide
example : check ([0, 0], 4) [(0, 1), (0, 1)] = false := by decide
example : check ([0, 0], 4) [(0, 1), (0, 2)] = false := by decide
example : check ([0, 0], 4) [(0, 2), (1, 2)] = false := by decide
example : check ([0, 0], 3) [(0, 2), (1, 2)] = false := by decide

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays
