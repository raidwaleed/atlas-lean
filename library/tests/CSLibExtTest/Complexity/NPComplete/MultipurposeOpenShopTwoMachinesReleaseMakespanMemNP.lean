/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespanMemNP

/-! # Tests of the multipurpose open-shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan

example : multipurposeOpenShopTwoMachinesReleaseMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeOpenShopTwoMachinesReleaseMakespan_mem_NP

-- Of three jobs on one machine, only the last two overlap.
example : check (((2, [[0]], [[1], [2], [2]], 5), [0, 0, 0]), [[(0, 0)], [(0, 1)], [(0, 2)]]) =
    false := by decide
example : check (((2, [[0]], [[1], [2], [2]], 5), [0, 0, 0]), [[(0, 0)], [(0, 1)], [(0, 3)]]) =
    true := by decide

-- Two lists differing only in order and multiplicity do not give distinct stages.
example : check (((2, [[0, 1], [1, 0, 1]], [], 0), []), []) = false := by decide
example : check (((2, [[0, 1], [1]], [], 0), []), []) = true := by decide

-- A third machine and a missing release date are rejected, whatever the certificate.
example (c : Certificate) : check (((3, [[0]], [], 0), []), c) = false := rfl
example (c : Certificate) : check (((2, [[0]], [[1]], 1), []), c) = false := rfl

-- Start exactly at release, finish exactly at the deadline, on the second machine.
private theorem accepts_tight : check (((2, [[1]], [[4]], 7), [3]), [[(1, 3)]]) = true := by decide

example : MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible ((2, [[1]], [[4]], 7), [3]) :=
  (sound _ _ accepts_tight).2

-- Too early, too late for a bound of `6`, and on a machine outside the machine set.
example : check (((2, [[1]], [[4]], 7), [3]), [[(1, 2)]]) = false := by decide
example : check (((2, [[1]], [[4]], 6), [3]), [[(1, 3)]]) = false := by decide
example : check (((2, [[1]], [[4]], 7), [3]), [[(0, 3)]]) = false := by decide

-- A zero-time operation can fall inside another interval. Positive-time overlaps conflict
-- when either the machine or the job is shared, but not otherwise.
example : check (((2, [[0], [0, 1]], [[5, 0]], 6), [0]), [[(0, 0), (0, 2)]]) = true := by decide
example : check (((2, [[0], [0, 1]], [[5, 1]], 6), [0]), [[(0, 0), (1, 2)]]) = false := by decide
example : check (((2, [[0, 1]], [[5], [1]], 6), [0, 0]), [[(0, 0)], [(0, 2)]]) = false := by decide
example : check (((2, [[0, 1]], [[5], [1]], 6), [0, 0]), [[(0, 0)], [(1, 2)]]) = true := by decide
example : check (((2, [[0, 1]], [[5], [1]], 6), [0, 0]), [[(0, 0)], [(0, 5)]]) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan
