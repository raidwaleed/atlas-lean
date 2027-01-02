/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SnakeCubeMemNP

/-!
# SNAKE CUBE verifier tests
-/

namespace CSLibExtTest.Complexity.NPComplete.SnakeCubeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SnakeCube

example : snakeCubeDec ∈ Cslib.Complexity.NP := snakeCube_mem_NP

private abbrev Cert := List ((ℕ × ℕ × ℕ) × (ℕ × Bool) × (ℕ × Bool))

-- A straight cube enters and leaves through opposite faces; a turn cube needs two axes.
example : check ((1, [false]), [((0, 0, 0), (0, true), (0, false))]) = true := by decide +kernel

example : check ((1, [true]), [((0, 0, 0), (0, true), (0, false))]) = false := by decide +kernel

example : check ((1, [true]), [((0, 0, 0), (0, true), (1, true))]) = true := by decide +kernel

-- A Hamiltonian path of the `2 × 2 × 2` cube that turns at every cell.
private def tour : Cert :=
  [((0, 0, 0), (1, false), (0, true)), ((1, 0, 0), (0, false), (1, true)),
    ((1, 1, 0), (1, false), (0, false)), ((0, 1, 0), (0, true), (2, true)),
    ((0, 1, 1), (2, false), (0, true)), ((1, 1, 1), (0, false), (1, false)),
    ((1, 0, 1), (1, true), (0, false)), ((0, 0, 1), (0, true), (1, true))]

example : check ((2, List.replicate 8 true), tour) = true := by decide +kernel

-- The same folding does not fit a straight second cube.
example : check ((2, true :: false :: List.replicate 6 true), tour) = false := by decide +kernel

-- Reversing the order without swapping entry and exit faces breaks the steps.
example : check ((2, List.replicate 8 true), tour.reverse) = false := by decide +kernel

-- Dropping the last entry leaves a cell of the cube empty.
example : check ((2, List.replicate 8 true), tour.take 7) = false := by decide +kernel

-- Dropping the last symbol too matches the lengths but not the volume.
example : check ((2, List.replicate 7 true), tour.take 7) = false := by decide +kernel

-- Going around one face twice turns at every step but visits each of its cells twice.
private def twice : Cert :=
  [((0, 0, 0), (1, false), (0, true)), ((1, 0, 0), (0, false), (1, true)),
    ((1, 1, 0), (1, false), (0, false)), ((0, 1, 0), (0, true), (1, false)),
    ((0, 0, 0), (1, true), (0, true)), ((1, 0, 0), (0, false), (1, true)),
    ((1, 1, 0), (1, false), (0, false)), ((0, 1, 0), (0, true), (1, true))]

example : check ((2, List.replicate 8 true), twice) = false := by decide +kernel

-- A coordinate outside the cube is rejected.
example : check ((1, [false]), [((0, 1, 0), (0, true), (0, false))]) = false := by decide +kernel

-- A side length of zero is malformed, even with no symbols or entries.
example : check ((0, []), []) = false := by decide +kernel

-- A truncated certificate fails to decode.
example : bitDecode (α := Cert) [true] = none := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.SnakeCubeMemNP
