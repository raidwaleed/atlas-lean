/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPGMemNP

/-!
# Tests for PARTITION INTO CLIQUES on B₀-CPG graphs
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG

open MetaMathlibExt.BitstringEncoding
open PartitionIntoCliques (PartitionIntoCliquesInstance)

example : partitionIntoCliquesBZeroCPGDec ∈ Cslib.Complexity.NP :=
  partitionIntoCliquesBZeroCPG_mem_NP

-- A string that does not decode to an instance is rejected.
example : partitionIntoCliquesBZeroCPGDec [true] = false := by
  have bad : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesBZeroCPGDec, bad]

-- A large edgeless graph needs no rows, but still needs one block per vertex.
example : check ((1024, [], 1024), []) = true := by decide

example : check ((1024, [], 1023), []) = false := by decide

private def input : PartitionIntoCliquesInstance := (3, [(2, 0)], 2)

-- The graph check asks for one independent vertex, irrespective of the clique bound.
example : graphQuery input = (3, [(2, 0)], 1) := rfl

-- One edge in reverse order and one omitted vertex.
example : check (input, [(0, 0), (2, 0)]) = true := by decide

-- Neither a missing edge nor a repeated vertex can save a block.
example : check (input, [(0, 0), (1, 0)]) = false := by decide

example : check (input, [(0, 0), (0, 0)]) = false := by decide

-- The two omitted vertices use up both blocks, so the single row has no label.
example : check (input, [(0, 0)]) = false := by decide

-- With two rows only the label 0 is allowed.
example : check (input, [(0, 1), (2, 1)]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG
