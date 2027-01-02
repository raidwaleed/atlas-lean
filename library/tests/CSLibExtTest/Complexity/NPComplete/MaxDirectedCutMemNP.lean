/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MaxDirectedCutMemNP

/-!
# MAX DIRECTED CUT certificate tests

Check selections on a three-vertex graph, repeated arcs, a zero threshold and the treatment
of noncanonical and undecodable inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxDirectedCutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut

example : maxDirectedCutDec ∈ Cslib.Complexity.NP := maxDirectedCut_mem_NP

private abbrev sample : MaxDirectedCutInstance := (3, [(0, 1), (0, 2), (1, 0)], 2)

-- Two arcs sharing a tail can leave the same side. Order in the certificate does not matter.
example : check sample [(0, 2), (0, 1)] = true := by decide

-- Opposite arcs cannot both leave the same side.
example : check sample [(0, 1), (1, 0)] = false := by decide

-- The arcs are separated, but `1 → 2` is not an input arc.
example : check sample [(0, 2), (1, 2)] = false := by decide

-- A single crossing arc does not meet the bound.
example : check sample [(0, 1)] = false := by decide

-- The input repeats an arc, even though the selection lists it only once.
example : check (2, [(0, 1), (0, 1)], 1) [(0, 1)] = false := by decide

-- The verifier checks even the unselected arcs for loops and out-of-range endpoints.
example : check (2, [(0, 1), (1, 1)], 1) [(0, 1)] = false := by decide
example : check (2, [(0, 1), (0, 2)], 1) [(0, 1)] = false := by decide

example : check (1, [], 0) [] = false := by decide

-- A noncanonical payload for `2` is allowed when the two arcs are distinct.
example : (bitDecode (delimit (delimit [] ++ [false]) ++
    delimit (delimit [] ++ [true]))).map (fun F => (F, check sample F)) =
    some ([(0, 2), (0, 1)], true) := by decide +kernel

-- Two spellings of `0 → 2` still give a repeated arc.
example : (bitDecode (delimit (delimit [] ++ [false]) ++
    delimit (delimit [] ++ [false, true]))).map (fun F => (F, check sample F)) =
    some ([(0, 2), (0, 2)], false) := by decide +kernel

example (F : List (ℕ × ℕ)) : (bitDecode [true]).elim false (fun i => check i F) = false := rfl

example (i : MaxDirectedCutInstance) : (bitDecode [true]).elim false (check i) = false := rfl

end CSLibExtTest.Complexity.NPComplete.MaxDirectedCutMemNP
