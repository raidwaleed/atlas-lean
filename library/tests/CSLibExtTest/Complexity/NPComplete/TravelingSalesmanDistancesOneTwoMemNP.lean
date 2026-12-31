/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwoMemNP

/-!
# Tests of the verifier for TRAVELING SALESMAN with distances 1 and 2

Check the closing edge, the singleton tour, the auxiliary lists, and the distinction between
malformed and noncanonical inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.TravelingSalesmanDistancesOneTwoMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open TravelingSalesmanDistancesOneTwo

example : travelingSalesmanDistancesOneTwoDec ∈ Cslib.Complexity.NP :=
  travelingSalesmanDistancesOneTwo_mem_NP

private def instanceTwo (b : ℕ) : Tsp.TspInstance := (2, [[0, 2], [2, 0]], b)

private def certTwo : Certificate := ([0, 1], [1, 0], [[0, 0], [0, 0]])

-- Both the outward and return edges cost two.
example : verify (instanceTwo 4, certTwo) = true := by decide
example : verify (instanceTwo 3, certTwo) = false := by decide

-- Understating the return cost cannot make a bound of three suffice.
example : verify (instanceTwo 3, ([0, 1], [1, 0], [[0, 0], [0]])) = false := by decide

-- Neither the loop indices nor the tour can repeat a city.
example : verify (instanceTwo 4, ([0, 0], [1, 0], [[0, 0], [0, 0]])) = false := by decide
example : verify (instanceTwo 4, ([0, 1], [1, 1], [[], []])) = false := by decide

example : verify ((1, [[0]], 1), ([0], [0], [[]])) = true := by decide

-- The decoder also reads the single false bit as the number two.
private def noncanonical := delimit [false] ++ bitEncode (([[0, 2], [2, 0]], 4) : List (List ℕ) × ℕ)

example : (bitDecode noncanonical).any (fun i => verify (i, certTwo)) = true := by decide
example : (bitDecode [true]).any (fun i => verify (i, certTwo)) = false := by decide

-- A tour of the stated cost does not excuse an asymmetric or out-of-range matrix.
example : verify ((2, [[0, 1], [2, 0]], 3), ([0, 1], [1, 0], [[0, 0], [0]])) = false := by decide

example : verify ((2, [[0, 3], [3, 0]], 6), ([0, 1], [1, 0], [[0, 0, 0], [0, 0, 0]])) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.TravelingSalesmanDistancesOneTwoMemNP
