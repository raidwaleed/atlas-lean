/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanMemNP

/-!
# Testing the labelled rectilinear tour verifier

The input points `(-1, 1)` and `(1, -2)` cost five units each way. The certificate charges one
extra unit per edge, so the two labels are twelve and six. A bound of nine misses the return trip.
-/

namespace CSLibExtTest.Complexity.NPComplete.RectilinearTravelingSalesmanMemNP

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

private def sites : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((2, 3), (1, 0)), ((1, 0), (0, 2))]

private def tour : ℕ × List (ℕ × ℕ) := (2, [(0, 12), (1, 6)])

example : verify ((sites, 10), tour) = true := by decide

example : verify ((sites, 9), tour) = false := by decide

-- This label pays for the first edge but not the return to the starting point.
example : verify ((sites, 10), (2, [(0, 12), (1, 5)])) = false := by decide

-- Distinct representations of the same point cannot receive different labels.
example : verify (([((2, 3), (1, 0)), ((0, 1), (3, 2))], 1),
    (2, [(0, 2), (1, 1)])) = false := by decide

-- One point is a valid tour: only the extra unit is charged.
example : verify ((sites.take 1, 1), (1, [(0, 1)])) = true := by decide

example : verify ((sites, 10), (1, tour.2)) = false := by decide

example : verify ((sites, 10), (2, [])) = false := by decide

example : rectilinearTravelingSalesmanDec ∈ Cslib.Complexity.NP :=
  rectilinearTravelingSalesman_mem_NP

end CSLibExtTest.Complexity.NPComplete.RectilinearTravelingSalesmanMemNP
