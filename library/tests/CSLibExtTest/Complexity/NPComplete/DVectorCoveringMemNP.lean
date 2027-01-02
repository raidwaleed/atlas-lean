/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DVectorCoveringMemNP

namespace MetaMathlibExt.Complexity.NPComplete.DVectorCovering

open MetaMathlibExt.BitstringEncoding

example : dVectorCoveringDec ∈ Cslib.Complexity.NP := dVectorCovering_mem_NP

-- Equal vectors at distinct positions can contribute independently. The first two vectors
-- cover both coordinates together and the third covers both on its own.
private def vectors : DVectorCoveringInstance :=
  (2, [[(1, 2), (2, 3)], [(1, 2), (2, 3)], [(1, 1), (1, 1)]], 2)

private def witness : Cert :=
  (6, [0, 0, 1], [(0, [(0, [3, 3, 0]), (1, [4, 4, 0])]),
    (1, [(0, [0, 0, 6]), (1, [0, 0, 6])])])

example : verify (bitEncode vectors, bitEncode witness) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp only [Valid, WellFormed, Indexed, Cell, vectors, witness, List.forall_mem_cons]
  simp [List.forall₂_cons]

-- The total reaches six, but one contribution exceeds half of six.
example : ¬ Cell vectors 6 [0, 0, 1] 0 0 [4, 2, 0] := by
  simp [Cell, vectors, List.forall₂_cons]

-- The third vector cannot be counted towards the first bin as well.
example : ¬ Cell vectors 6 [0, 0, 1] 0 0 [0, 0, 6] := by
  simp [Cell, List.forall₂_cons]

-- Repeating a coordinate does not excuse omitting the next one.
example : ¬ Indexed 2 [(0, [3, 3, 0]), (0, [3, 3, 0])] := by
  simp [Indexed]

end MetaMathlibExt.Complexity.NPComplete.DVectorCovering
