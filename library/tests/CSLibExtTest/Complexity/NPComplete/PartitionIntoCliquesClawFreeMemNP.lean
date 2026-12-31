/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesClawFreeMemNP

/-!
# Sparse certificates for PARTITION INTO CLIQUES on claw-free graphs

These examples test the decoded verifier at and below the block bound, with invalid redirections
and with claws in either edge orientation. The decision problem rejects the empty input.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesClawFreeMemNP

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesClawFree

example : partitionIntoCliquesClawFreeDec ∈ Cslib.Complexity.NP :=
  partitionIntoCliquesClawFree_mem_NP

private def accepts (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ) (R : List (ℕ × ℕ)) : Bool :=
  verify ((n, E, K), R.length, R)

-- A triangle and an isolated vertex: two blocks, with vertices 0 and 2 redirected to 1.
example : accepts 4 [(0, 1), (1, 2), (2, 0)] 2 [(0, 1), (2, 1)] = true := by decide

-- One block fewer fails, both with the same redirections and with the isolated vertex added.
example : accepts 4 [(0, 1), (1, 2), (2, 0)] 1 [(0, 1), (2, 1)] = false := by decide
example : accepts 4 [(0, 1), (1, 2), (2, 0)] 1 [(0, 1), (2, 1), (3, 1)] = false := by decide

-- The two redirected vertices of a triangle in a large graph form one block with their target.
example : accepts 1024 [(0, 1), (1, 2), (2, 0)] 1022 [(0, 1), (2, 1)] = true := by decide

-- With no savings required, even a very large edgeless graph needs no redirections.
example : accepts 1000000 [] 1000000 [] = true := by decide

-- The two vertices redirected to 1 are not adjacent to each other.
example : accepts 3 [(0, 1), (1, 2)] 1 [(0, 1), (2, 1)] = false := by decide

-- Neither chains nor two distinct targets for the same vertex are allowed.
example : accepts 3 [(0, 1), (1, 2)] 1 [(0, 1), (1, 2)] = false := by decide
example : accepts 3 [(0, 1), (1, 2)] 1 [(1, 0), (1, 2)] = false := by decide

-- A claw is forbidden even when every vertex could be a singleton, in either orientation of its
-- edges.
example : accepts 4 [(0, 1), (0, 2), (0, 3)] 4 [] = false := by decide +kernel
example : accepts 4 [(1, 0), (0, 2), (3, 0)] 4 [] = false := by decide +kernel

-- A vertex of degree three whose neighbours are not independent is no claw: `K₄` is one block,
-- and the paw (a triangle with a pendant edge) takes two blocks but not one.
example : accepts 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 1 [(1, 0), (2, 0), (3, 0)] =
    true := by
  decide +kernel
example : accepts 4 [(0, 1), (0, 2), (0, 3), (1, 2)] 2 [(1, 0), (2, 0)] = true := by
  decide +kernel
example : accepts 4 [(0, 1), (0, 2), (0, 3), (1, 2)] 1 [(1, 0), (2, 0), (3, 0)] = false := by
  decide +kernel

-- The reverse orientation of an input edge is available for redirection.
example : decide ((2, 0) ∈ arcs [(0, 2)]) = true := by decide

-- A zero bound, duplicate edges, a false length and a missing instance are rejected.
example : accepts 0 [] 0 [] = false := by decide
example : accepts 2 [(0, 1), (1, 0)] 2 [] = false := by decide
example : verify ((2, [(0, 1)], 1), 1, []) = false := by decide
example : partitionIntoCliquesClawFreeDec [] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesClawFreeMemNP
