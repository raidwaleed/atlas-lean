/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesMemNP

/-!
# Tests for the TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES verifier

The decoded check runs on an instance with delay values `1` and `0` and two jobs, each
with one unit of work on each machine: job `0` has delay `1`, job `1` delay `0`. Job `0` runs on
`M₁` in `[0, 1)` and on `M₂` in `[2, 3)`, job `1` on `M₁` in `[1, 2)` and on `M₂` in `[3, 4)`, so
the makespan is `4`. The certificate lists FLOW-SHOP SCHEDULING's instance with two processors, the
task lengths and the bound, and then the start times of the jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues

open MetaMathlibExt.BitstringEncoding

example : twoMachineFlowShopTwoDelayValuesDec ∈ Cslib.Complexity.NP :=
  twoMachineFlowShopTwoDelayValues_mem_NP

-- The instance with bound `K`.
private abbrev two (K : ℕ) : TwoMachineFlowShopTwoDelayValuesInstance :=
  (1, 0, [(1, 1, 1), (1, 1, 0)], K)

-- A certificate with bound `D` and start rows `S`.
private abbrev cert (D : ℕ) (S : List (List ℕ)) : Cert :=
  ((2, [[1, 1], [1, 1]], D), S)

-- The schedule meets the bound `4` exactly.
example : fits (two 4) (cert 4 [[0, 2], [1, 3]]) = true := by decide

-- One below, the bound `3` is missed by job `1`.
example : fits (two 3) (cert 3 [[0, 2], [1, 3]]) = false := by decide

-- Both jobs on `M₂` at time `2`: every delay and completion time is met, but `M₂` runs two tasks
-- at once.
example : fits (two 4) (cert 4 [[0, 2], [1, 2]]) = false := by decide

-- Job `0` on `M₂` at time `1`: FLOW-SHOP SCHEDULING's conditions hold, but the delay `1` of job
-- `0` is not kept.
example : fits (two 4) (cert 4 [[0, 1], [1, 3]]) = false := by decide

-- Listed task lengths that are not those of the jobs: with a length `0` for job `0` on `M₂`, the
-- schedule would fit the bound `3`.
example : fits (two 3) ((2, [[1, 0], [1, 1]], 3), [[0, 2], [1, 2]]) = false := by decide

-- A delay outside the two values is rejected.
example : fits (1, 0, [(1, 1, 2), (1, 1, 0)], 5) (cert 5 [[0, 3], [1, 4]]) = false := by decide

-- With the bound `0`, a job without work fits with any certificate.
example : fits (0, 0, [(0, 0, 0)], 0) ((0, [], 0), []) = true := by decide

-- The shared verifier rejects a certificate string that does not decode.
example : (bitDecode (α := Inst × Cert) (delimit (bitEncode (two 4)) ++ [true])).elim false
    (fun p => fits p.1 p.2) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues
