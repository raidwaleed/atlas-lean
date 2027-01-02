/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TotalLateWorkMemNP

/-! # Tests for the total late work verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.TotalLateWork

open BitstringEncoding

example : totalLateWorkDec ∈ Cslib.Complexity.NP := totalLateWork_mem_NP

-- The second listed job runs first. It straddles its due date; the first is entirely late.
private def jobs (K : ℕ) : TotalLateWorkInstance := ([(2, 0), (3, 2)], K)

private def schedule : List Row := [((3, 5), (2, 2), (2, 3)), ((0, 3), (1, 3), (1, 1))]

example : check (jobs 3) schedule = true := by decide

example : check (jobs 2) schedule = false := by decide

-- The claimed first suffix total omits the second job's late unit.
example : check (jobs 3) [((3, 5), (2, 2), (2, 2)), ((0, 3), (1, 3), (1, 1))] = false := by
  decide

-- Zero-duration jobs still need distinct starts, even for identical input pairs.
example : check ([(0, 0), (0, 0)], 0)
    [((0, 0), (0, 0), (2, 0)), ((0, 0), (0, 0), (1, 0))] = false := by decide

example : check ([(0, 0), (0, 0)], 0)
    [((0, 0), (0, 0), (2, 0)), ((1, 1), (0, 0), (1, 0))] = true := by decide

example : check ([], 0) [] = true := by decide

-- Malformed instance and certificate encodings.
example : totalLateWorkDec [true] = false := by rfl
example : bitDecode (α := TotalLateWorkInstance × List Row)
    (delimit (bitEncode (([], 0) : TotalLateWorkInstance)) ++ [true]) = none := by rfl

end MetaMathlibExt.Complexity.NPComplete.TotalLateWork
