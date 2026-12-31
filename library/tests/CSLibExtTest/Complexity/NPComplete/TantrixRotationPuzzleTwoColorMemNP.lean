/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleTwoColorMemNP

/-! # Two-color Tantrix: verifier tests -/

namespace CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleTwoColorMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

example : twoColorDec ∈ Cslib.Complexity.NP := twoColor_mem_NP

example : verify ([], []) = true := by decide
example : twoColorDec [true] = false := by rfl
example : verify ([], [0]) = false := by decide

-- Edge 1 of the left tile meets edge 4 of the right tile. One turn changes blue to red.
private def neighbors : TantrixRotationPuzzleInstance :=
  [((0, 0), [2, 2, 0, 0, 0, 0]), ((1, 0), [0, 0, 0, 0, 0, 0])]

example : verify (neighbors, [0, 0]) = false := by decide +kernel
example : verify (neighbors, [1, 0]) = true := by decide +kernel

-- Code 7 stands for no turn, not one turn.
example : verify (neighbors, [7, 0]) = false := by decide +kernel

-- The two payloads for 2 must give the same position, despite the implicit top bit.
example : Option.map distinct (bitDecode (delimit (delimit (delimit [false])) ++
    delimit (delimit (delimit [false, true])))) = some false := by decide +kernel

-- Six red edges are allowed, but five are not.
example : legal [0, 0, 0, 0, 0] = false := by decide +kernel

#print axioms twoColor_mem_NP

end CSLibExtTest.Complexity.NPComplete.TantrixRotationPuzzleTwoColorMemNP
