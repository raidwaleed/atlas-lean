/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreewidthHamiltonianMemNP

/-!
# Tests for the TREEWIDTH on Hamiltonian graphs verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian

-- The triangle `0 - 1 - 2 - 0`: the cycle `0, 1, 2` and one bag holding all three vertices.
private def triangle : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]

private def rows : List Row := [(0, 0, []), (1, 1, [0]), (2, 2, [0, 1])]

example : check ((3, triangle, 2), [0, 1, 2], rows) = true := by
  decide +kernel

-- The bag of `2` has two other vertices, more than `K = 1` allows.
example : check ((3, triangle, 1), [0, 1, 2], rows) = false := by
  decide +kernel

-- The list `0, 1, 1` misses vertex `2`.
example : check ((3, triangle, 2), [0, 1, 1], rows) = false := by
  decide +kernel

-- The path `0 - 1 - 2` has no edge back from `2` to `0`.
example : check ((3, [(0, 1), (1, 2)], 2), [0, 1, 2], rows) = false := by
  decide +kernel

-- A repeated edge is invalid in either orientation.
example : check ((3, (0, 1) :: triangle, 2), [0, 1, 2], rows) = false := by
  decide +kernel

example : check ((3, (1, 0) :: triangle, 2), [0, 1, 2], rows) = false := by
  decide +kernel

-- The last row repeats the key `1` instead of naming vertex `2`.
example : check ((3, triangle, 2), [0, 1, 2],
    [(0, 0, []), (1, 1, [0]), (1, 2, [0, 1])]) = false := by
  decide +kernel

example : treewidthHamiltonianDec ∈ Cslib.Complexity.NP :=
  treewidthHamiltonian_mem_NP

end MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian
