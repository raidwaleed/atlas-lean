/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardinessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness

example : twoMachineSingleServerUnitWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  twoMachineSingleServerUnitWeightedTardiness_mem_NP

-- A job with setup 2, weight 3 and due date 1 costs 6 when started at zero.
private def oneJob : TwoMachineSingleServerUnitInstance := ([(2, 3, 1)], 6)

private def record (indices costs : List ℕ) : Cert := (indices, costs, [0], [0])

example : check oneJob (record [0, 1] [0, 6]) = true := by decide
example : check oneJob (record [1, 0, 1] [0, 6]) = true := by decide

-- An understated cost, a missing terminal index and an excessive final budget are rejected.
example : check oneJob (record [0, 1] [0, 5]) = false := by decide
example : check oneJob (record [0] [0, 6]) = false := by decide
example : check oneJob (record [0, 1] [0, 7]) = false := by decide
example : twoMachineSingleServerUnitWeightedTardinessDec [true] = false := by rfl

-- Overlapping positive setups are not allowed, even when the jobs are on different machines.
example : check ([(1, 0, 0), (1, 0, 0)], 0) ([0, 1, 2], [0, 0, 0], [0, 1], [0, 0]) =
    false := by decide

-- Empty setups can coincide, but the processing slots still require different machines.
example : check ([(0, 1, 2), (0, 1, 2)], 0) ([0, 1, 2], [0, 0, 0], [0, 1], [0, 0]) =
    true := by decide
example : check ([(0, 1, 2), (0, 1, 2)], 0) ([0, 1, 2], [0, 0, 0], [0, 0], [0, 0]) =
    false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitWeightedTardiness
