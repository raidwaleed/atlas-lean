/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesMemNP

/-! # Tests for the unit flow shop verifier with delays and release dates -/

namespace CSLibExtTest.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesMemNP

open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimes

example : unitFlowShopTransportationDelaysReleaseTimesDec ∈ Cslib.Complexity.NP :=
  unitFlowShopTransportationDelaysReleaseTimes_mem_NP

private def runCheck (i : Input) (starts : List (ℕ × ℕ)) := check (i, starts)

example : runCheck ([], 0) [] = true := by decide

-- Identical jobs with distinct starts. They finish at 5 and 6, exactly meeting the bound.
private def jobs : List (ℕ × ℕ) := [(1, 2), (1, 2)]
private def starts : List (ℕ × ℕ) := [(1, 4), (2, 5)]

example : runCheck (jobs, 11) starts = true := by decide
example : runCheck (jobs, 10) starts = false := by decide
example : runCheck (jobs, 11) [(1, 4)] = false := by decide
-- Identical jobs cannot share both starts.
example : runCheck (jobs, 11) [(1, 4), (1, 4)] = false := by decide
-- Conflicts on the first and second machines respectively, with the bound met.
example : runCheck (jobs, 11) [(1, 4), (1, 5)] = false := by decide
example : runCheck (jobs, 12) [(1, 5), (2, 5)] = false := by decide
-- Starting too early on the first machine, then on the second.
example : runCheck ([(1, 2)], 4) [(0, 3)] = false := by decide
example : runCheck ([(1, 2)], 4) [(1, 3)] = false := by decide

end CSLibExtTest.Complexity.NPComplete.UnitFlowShopTransportationDelaysReleaseTimesMemNP
