/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactorsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors

open MetaMathlibExt.BitstringEncoding

example : multiprocessorSchedulingSpeedFactorsDec ∈ Cslib.Complexity.NP :=
  multiprocessorSchedulingSpeedFactors_mem_NP

-- Two tasks share a processor of speed 3/2 and meet the deadline exactly, leaving one idle.
private def sample : MultiprocessorSchedulingSpeedFactorsInstance := ([1, 2], [(1, 1), (3, 2)], 2)

example : check sample [1, 1] = true := by decide

-- Each task fits alone on the slower processor, but their combined load is too large.
example : check sample [0, 1] = true := by decide
example : check sample [0, 0] = false := by decide

-- The verifier rejects a short list and an out-of-range index.
example : check sample [0] = false ∧ check sample [2, 0] = false := by decide

example (js : List ℕ) : (bitDecode [true]).any (fun i => check i js) = false := rfl

-- A noncanonical one-bit length payload still decodes to two.
example :
    (bitDecode (delimit (delimit [false]) ++ bitEncode (([(1, 1)], 2) : List (ℕ × ℕ) × ℕ))).map
      (fun i => (i.1, check i [0])) = some ([2], true) := by decide

-- The speed of an idle processor is still validated, and the first speed must be one.
example : check ([], [(1, 1), (1, 0)], 1) [] = false := by decide
example : check ([], [(3, 2)], 1) [] = false := by decide

-- No lengths means no certificate entries and no load obligations.
example : check ([], [(1, 1)], 1) [] = true := by decide

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
