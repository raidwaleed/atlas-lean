/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsMemNP

/-!
# Unit open shop with release dates: certificate tests

Check a two-machine shop at its release and due boundaries, both kinds of collision, the
budget for deferred jobs and decoding on inputs that are not canonical encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitOpenShopReleaseLateJobsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs

example : unitOpenShopReleaseLateJobsDec ∈ Cslib.Complexity.NP :=
  unitOpenShopReleaseLateJobs_mem_NP

private def shop (K : ℕ) : UnitOpenShopReleaseLateJobsInstance :=
  (2, [([1, 1], 1, 3), ([1, 1], 1, 3)], K)

private def accepts (K : ℕ) (rows : List (List ℕ)) : Bool :=
  check (shop K) rows

-- The jobs swap machines after one unit and finish exactly at the due date.
example : accepts 0 [[1, 2], [2, 1]] = true := by decide +kernel

-- Both jobs use the same machine at time 1; alternatively one job uses both machines at once.
example : accepts 0 [[1, 2], [1, 2]] = false := by decide +kernel
example : accepts 1 [[1, 1], []] = false := by decide +kernel

-- One deferred job consumes exactly one unit of the budget.
example : accepts 1 [[], [1, 2]] = true := by decide +kernel
example : accepts 0 [[], [1, 2]] = false := by decide +kernel

-- Starting before release or at the due date is not allowed in a recorded row.
example : accepts 1 [[0, 1], []] = false := by decide +kernel
example : accepts 1 [[2, 3], []] = false := by decide +kernel

-- An empty shop with the noncanonical payload `[false]` for two machines.
example : (bitDecode (α := UnitOpenShopReleaseLateJobsInstance) (delimit [false] ++ delimit [])).any
    (fun i => check i []) = true := by decide +kernel

-- Deferral cannot repair malformed processing times, and even an empty shop needs a machine.
example : check (1, [([2], 0, 0)], 1) [[]] = false := by decide +kernel
example : check (0, [], 0) [] = false := by decide +kernel

-- A truncated row and a missing job row cannot stand for deferral.
example : (bitDecode (α := List (List ℕ)) [true]).any (check (shop 2)) = false := by decide +kernel
example : accepts 2 [[]] = false := by decide +kernel

-- Zipping jobs with rows must not silently discard an extra row.
example : accepts 1 [[1, 2], [2, 1], []] = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.UnitOpenShopReleaseLateJobsMemNP
