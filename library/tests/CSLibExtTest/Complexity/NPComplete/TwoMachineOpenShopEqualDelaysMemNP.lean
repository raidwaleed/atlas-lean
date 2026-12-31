/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysMemNP

/-!
# Tests for the two-machine open shop with equal delays verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays
open MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues
  (TwoMachineFlowShopTwoDelayValuesInstance)

example : twoMachineOpenShopEqualDelaysDec ∈ Cslib.Complexity.NP :=
  twoMachineOpenShopEqualDelays_mem_NP

private abbrev jobs : TwoMachineFlowShopTwoDelayValuesInstance :=
  (1, 1, [(1, 1, 1), (1, 1, 1)], 3)

private abbrev forward : Entry := ((0, 1), (2, 3), 2)
private abbrev backward : Entry := ((2, 3), (0, 1), 2)

-- Identical jobs can run in opposite directions with exactly the required wait.
example : Valid jobs [forward, backward] := by decide

-- Identical entries at distinct positions must still be compared.
example : ¬ Valid jobs [forward, forward] := by decide

-- Nonadjacent positions can conflict even when adjacent positions do not.
example : ¬ Valid (1, 1, [(1, 1, 1), (1, 1, 1), (1, 1, 1)], 3)
    [forward, backward, forward] := by decide

-- One entry short, and an incorrect end of the waiting interval.
example : ¬ Valid jobs [forward] := by decide

example : jobOK 1 3 (1, 1, 1) ((0, 1), (2, 3), 1) = false := by decide

-- Duplicate zero-duration intervals, unlike positive ones, meet the non-overlap condition.
example : Valid (0, 0, [(0, 0, 0), (0, 0, 0)], 0)
    [((0, 0), (0, 0), 0), ((0, 0), (0, 0), 0)] := by decide

-- Empty jobs and empty certificate are valid, but a truncated frame is not.
example : Valid (0, 0, [], 0) [] := by decide

example : twoMachineOpenShopEqualDelaysDec [true] = false := rfl

example : bitDecode (α := List Entry) [true] = none := rfl

end CSLibExtTest.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysMemNP
