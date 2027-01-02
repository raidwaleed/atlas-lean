/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BusOutMemNP

/-!
# Tests for `CSLibExt.Complexity.NPComplete.BusOutMemNP`

The check runs on instances and lists of moves `(u, j, x, k)`: bus `u`, spot `j`, and the bus's
colour `x` and seats `k` before the move. Two buses of capacity one, bus 0 blocking bus 1, and
passengers of colours 1 then 0: bus 0 must leave traffic first, and nobody can board before bus 1
has a spot too, so the run needs two spots. It is accepted with two spots and rejected with one,
and each broken certificate below is rejected.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BusOut

/-- The instance with `s` spots. -/
private abbrev twoBuses (s : ℕ) : BusOutInstance := ([(0, 1), (1, 1)], [(1, 0)], [1, 0], s)

/-- Dispatch bus 0 to spot 0 and bus 1 to spot 1, then board bus 1 and bus 0. -/
private def goodRun : List Move := [(0, 0, 0, 1), (1, 1, 1, 1), (1, 1, 1, 1), (0, 0, 0, 1)]

/-- With two spots the run is accepted. -/
example : check (twoBuses 2, goodRun) = true := by decide +kernel

/-- With one spot the second dispatch has no spot below `s`. -/
example : check (twoBuses 1, goodRun) = false := by decide +kernel

/-- Bus 1 cannot leave first: bus 0 blocks it. -/
example : check (twoBuses 2, [(1, 1, 1, 1), (1, 1, 1, 1), (0, 0, 0, 1), (0, 0, 0, 1)]) = false := by
  decide +kernel

/-- Bus 1 cannot take spot 0, where bus 0 is parked. -/
example : check (twoBuses 2, [(0, 0, 0, 1), (1, 0, 1, 1), (1, 0, 1, 1), (0, 0, 0, 1)]) = false := by
  decide +kernel

/-- The first passenger has colour 1, so it cannot board bus 0 of colour 0. -/
example : check (twoBuses 2, [(0, 0, 0, 1), (1, 1, 1, 1), (0, 0, 0, 1), (1, 1, 1, 1)]) = false := by
  decide +kernel

/-- A run that stops before everyone has boarded does not empty the configuration. -/
example : check (twoBuses 2, goodRun.take 3) = false := by decide +kernel

/-- Two buses of colour 1 and two passengers of colour 1, with two spots. -/
private abbrev sameColour : BusOutInstance := ([(1, 1), (1, 1)], [], [1, 1], 2)

/-- Boarding first is accepted. -/
example : check (sameColour, [(0, 0, 1, 1), (0, 0, 1, 1), (1, 0, 1, 1), (1, 0, 1, 1)]) = true := by
  decide +kernel

/-- A dispatch while the first passenger could board bus 0 is rejected. -/
example : check (sameColour, [(0, 0, 1, 1), (1, 1, 1, 1), (0, 0, 1, 1), (1, 1, 1, 1)]) = false := by
  decide +kernel

/-- One bus and one passenger: dispatch, then board. -/
private def oneRun : List Move := [(0, 0, 0, 1), (0, 0, 0, 1)]

/-- One bus of colour 0 and capacity 1, one passenger of colour 0, one spot, and the edges `E`. -/
private abbrev oneBus (E : List (ℕ × ℕ)) : BusOutInstance := ([(0, 1)], E, [0], 1)

/-- Without blocking edges the run is accepted. -/
example : check (oneBus [], oneRun) = true := by decide +kernel

/-- A bus that blocks itself is never free. -/
example : check (oneBus [(0, 0)], oneRun) = false := by decide +kernel

/-- An edge to a missing bus is rejected. -/
example : check (oneBus [(0, 1)], oneRun) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.BusOut
