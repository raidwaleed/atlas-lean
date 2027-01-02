/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KPlumberMemNP

/-! # KPLUMBER: membership and verifier tests -/

namespace CSLibExtTest.Complexity.NPComplete.KPlumber

open MetaMathlibExt.Complexity.NPComplete.KPlumber

example : kPlumberDec ∈ Cslib.Complexity.NP := kPlumber_mem_NP

private abbrev north : Tile := (true, false, false, false)
private abbrev east : Tile := (false, true, false, false)
private abbrev south : Tile := (false, false, true, false)
private abbrev west : Tile := (false, false, false, true)

-- Two north-facing ends can be turned to meet horizontally or vertically.
example : check (1, 2, [north, north]) [[east, west]] = true := by decide +kernel
example : check (2, 1, [north, north]) [[south], [north]] = true := by decide +kernel

-- The facing sides agree, but both outer ends would be open.
example : check (1, 2, [north, north]) [[west, east]] = false := by decide +kernel
example : check (2, 1, [north, north]) [[north], [south]] = false := by decide +kernel

-- A closed grid is not enough: each position must be a rotation of its input tile.
example : check (1, 2, [north, north]) [[blank, blank]] = false := by decide +kernel
example : check (1, 2, [east, blank]) [[east, blank]] = false := by decide +kernel

-- A matching prefix is insufficient, and the rows must have the specified width.
example : check (1, 2, [blank]) [[blank, blank]] = false := by decide +kernel
example : check (1, 1, [blank, blank]) [[blank]] = false := by decide +kernel
example : check (2, 1, [blank, blank]) [[], [blank, blank]] = false := by decide +kernel

-- A zero dimension and an undecodable input are rejected.
example : check (1, 0, []) [[]] = false := by decide +kernel
example : kPlumberDec [] = false := by rfl

#print axioms kPlumber_mem_NP

end CSLibExtTest.Complexity.NPComplete.KPlumber
