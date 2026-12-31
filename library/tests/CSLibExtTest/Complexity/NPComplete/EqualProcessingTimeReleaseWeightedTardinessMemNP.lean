/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardinessMemNP

/-! # Tests for the equal-processing-time weighted tardiness verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness

open BitstringEncoding

example : equalProcessingTimeReleaseWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  equalProcessingTimeReleaseWeightedTardiness_mem_NP

-- Empty job list, and an input that does not decode.
example : check ((1, [], 0), []) = true := by decide
example : equalProcessingTimeReleaseWeightedTardinessDec [] = false := rfl

-- Release at 1, finish at 3, due at 2, weight 3: the exact cost is 3.
private def oneJob (K : ℕ) : Inst := (2, [(1, 2, 3)], K)

example : check (oneJob 3, [1]) = true := by decide
example : check (oneJob 2, [1]) = false := by decide
example : check (oneJob 3, [0]) = false := by decide

-- Every job needs exactly one start time.
example : check (oneJob 3, []) = false := by decide
example : check (oneJob 3, [1, 3]) = false := by decide

-- The noncanonical payload [false] also decodes to processing time 2.
example : (bitDecode (delimit [false] ++ bitEncode (oneJob 3).2)).map (fun i => check (i, [1])) =
    some true := by decide

-- Neither a zero processing time nor a zero weight is allowed.
example : check ((0, [], 0), []) = false := by decide
example : check ((1, [(0, 1, 0)], 0), [0]) = false := by decide

-- Identical jobs must still occupy distinct, non-overlapping intervals.
private def twins : Inst := (2, [(0, 4, 1), (0, 4, 1)], 0)

example : check (twins, [0, 2]) = true := by decide
example : check (twins, [2, 0]) = true := by decide
example : check (twins, [0, 1]) = false := by decide
example : check (twins, [0, 0]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness
