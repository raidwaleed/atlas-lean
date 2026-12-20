/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeColorabilityMonopolarMemNP

/-!
# Tests for the monopolar 3-colorability verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityMonopolarMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityMonopolar

example : threeColorabilityMonopolarDec ∈ Cslib.Complexity.NP := threeColorabilityMonopolar_mem_NP

-- A path on three vertices, with the second edge reversed and many isolated vertices.
private def path : ThreeColorabilityMonopolarInstance := (1000000, [(0, 1), (2, 1)])

private def witness (B : List ℕ) (cs : List (ℕ × ℕ)) := bitEncode (B, cs)

example : verify (bitEncode path, witness [1] [(0, 1), (0, 1)]) = true := by decide +kernel

-- Keeping the whole path on the cluster side violates transitivity.
example : verify (bitEncode path, witness [0, 1, 2] [(0, 1), (0, 1)]) = false := by decide +kernel

-- Omitting both ends of an edge violates independence on the other side.
example : verify (bitEncode path, witness [0] [(0, 1), (0, 1)]) = false := by decide +kernel

-- A valid partition does not excuse inconsistent colors at the common vertex.
example : verify (bitEncode path, witness [1] [(0, 1), (0, 2)]) = false := by decide +kernel

-- A triangle can lie entirely on the cluster side.
example : verify (bitEncode ((3, [(0, 1), (2, 1), (0, 2)]) : ThreeColorabilityMonopolarInstance),
    witness [0, 1, 2] [(0, 1), (2, 1), (0, 2)]) = true := by decide +kernel

example : verify (bitEncode ((0, []) : ThreeColorabilityMonopolarInstance), witness [] []) =
    true := by decide

-- The raw endpoint `[false]` decodes to 2 and matches its canonical occurrence in the witness.
example : verify (delimit (bitEncode (3 : ℕ)) ++ delimit (delimit [false] ++ bitEncode (1 : ℕ)),
    witness [2] [(0, 1)]) = true := by decide +kernel

-- A loop, an incomplete input frame and an incomplete certificate frame are all rejected.
example : verify (bitEncode ((1, [(0, 0)]) : ThreeColorabilityMonopolarInstance),
    witness [0] [(0, 1)]) = false := by decide

example : verify ([true], witness [] []) = false := by decide
example : verify (bitEncode ((0, []) : ThreeColorabilityMonopolarInstance), [true]) =
    false := by decide

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityMonopolarMemNP
