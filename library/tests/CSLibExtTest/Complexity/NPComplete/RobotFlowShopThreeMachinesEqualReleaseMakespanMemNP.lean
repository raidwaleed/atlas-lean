/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespanMemNP

/-!
# Tests of the robot flow shop verifier

The two transports of each job share one robot with both transports of every other job.
-/

namespace CSLibExtTest.RobotFlowShopThreeMachinesEqualReleaseMakespan

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan

example : robotFlowShopThreeMachinesEqualReleaseMakespanDec ∈ Cslib.Complexity.NP :=
  robotFlowShopThreeMachinesEqualReleaseMakespan_mem_NP

private def twins : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance :=
  ([(2, 2, 0), (2, 2, 0)], 1, 12)

-- Start times of the two jobs: operation, transport, operation, transport, operation.
private def first : Row := (0, 1, 3, 4, 6)
private def second : Row := (1, 6, 8, 9, 11)

-- Equal job data, touching robot intervals and a final completion exactly at the deadline.
example : check (twins, [first, second]) = true := by decide +kernel

-- The second job's first transport overlaps the first job's second transport only.
example : check (twins, [first, (1, 3, 5, 7, 9)]) = false := by decide +kernel

-- Two identical rows are not exempt from conflict checking.
example : check (twins, [first, first]) = false := by decide +kernel

-- A missing row, a last operation before its transport ends, and a completion past the deadline.
example : check (twins, [first]) = false := by decide +kernel
example : check (twins, [first, (1, 6, 8, 9, 10)]) = false := by decide +kernel
example : check (twins, [first, (1, 6, 8, 9, 12)]) = false := by decide +kernel

-- An undecodable input.
example : robotFlowShopThreeMachinesEqualReleaseMakespanDec [] = false := by
  have h : bitDecode (α := RobotFlowShopThreeMachinesEqualReleaseMakespanInstance) [] = none := rfl
  simp [robotFlowShopThreeMachinesEqualReleaseMakespanDec, h]

-- A zero-time move inside another transport is allowed; the release date still applies.
private def emptyMove (release : ℕ) : RobotFlowShopThreeMachinesEqualReleaseMakespanInstance :=
  ([(2, 2, 0), (0, 0, release)], 1, 7)

private def withEmpty : List Row := [first, (1, 2, 2, 3, 3)]

example : check (emptyMove 1, withEmpty) = true := by decide +kernel
example : check (emptyMove 2, withEmpty) = false := by decide +kernel

end CSLibExtTest.RobotFlowShopThreeMachinesEqualReleaseMakespan
