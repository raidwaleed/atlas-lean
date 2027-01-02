/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopConstantTransportMemNP

/-!
# Tests for the F2;R1|t_j=T|C_max verifier

The check runs on decoded instances and certificates. In the main instance two jobs each need one
unit on `M₁`, one unit of transport and one unit on `M₂`: job `0` uses `M₁`, the robot and `M₂` in
`[0, 1)`, `[1, 2)` and `[2, 3)`, and job `1` each one unit later, so the makespan is `4`. A
certificate lists, for every job, its start times on `M₁`, the robot and `M₂`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport

example : robotFlowShopConstantTransportDec ∈ Cslib.Complexity.NP :=
  robotFlowShopConstantTransport_mem_NP

-- Two unit jobs with transport time `1` and bound `K`.
private abbrev units (K : ℕ) : RobotFlowShopConstantTransportInstance := ([(1, 1), (1, 1)], 1, K)

-- The schedule meets the bound `4` exactly.
example : Valid (units 4) [(0, 1, 2), (1, 2, 3)] := by decide

-- One below, the bound `3` is missed by job `1`.
example : ¬ Valid (units 3) [(0, 1, 2), (1, 2, 3)] := by decide

-- Job `1` has no work on `M₁`, and both jobs ride the robot in `[1, 2)`: every precedence and the
-- bound `4` hold and neither machine runs two jobs at once, but the robot carries two jobs at once.
example : ¬ Valid ([(1, 1), (0, 1)], 1, 4) [(0, 1, 2), (0, 1, 3)] := by decide

-- With transport time `0` instead of `1` the schedule fits the bound `3`, but the transport time of
-- the instance is `1`.
example : Valid ([(1, 1), (1, 1)], 0, 3) [(0, 1, 1), (1, 2, 2)] := by decide

example : ¬ Valid (units 3) [(0, 1, 1), (1, 2, 2)] := by decide

-- With the bound `0` a job without work fits when the transport time is `0` and not when it is `1`,
-- and without jobs any transport time fits.
example : Valid ([(0, 0)], 0, 0) [(0, 0, 0)] := by decide

example : ¬ Valid ([(0, 0)], 1, 0) [(0, 0, 0)] := by decide

example : Valid ([], 5, 0) [] := by decide

-- A certificate that leaves out job `1` is rejected.
example : ¬ Valid (units 4) [(0, 1, 2)] := by decide

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport
