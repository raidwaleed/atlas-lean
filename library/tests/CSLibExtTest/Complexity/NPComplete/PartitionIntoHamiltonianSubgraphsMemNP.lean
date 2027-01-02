/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsMemNP

/-! # Tests of the directed cycle-cover verifier -/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphs

example : partitionIntoHamiltonianSubgraphsDec ∈ Cslib.Complexity.NP :=
  partitionIntoHamiltonianSubgraphs_mem_NP

-- Decode the instance and certificate together, as in the typed verifier.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode (delimit q.1 ++ q.2) with
  | some z => check z
  | none => false

-- No vertices need covering. A truncated frame is not an empty certificate or input.
example : verify ([false], []) = true := by decide
example : verify ([false], [true]) = false := by decide
example : verify ([true], []) = false := by decide

-- The target of 1 → 2 uses the noncanonical payload [false] for 2.
private def cycleFrames : List Bool :=
  delimit (bitEncode ((0, 1) : ℕ × ℕ)) ++ delimit (delimit [true] ++ [false]) ++
    delimit (bitEncode ((2, 0) : ℕ × ℕ))

private def cycleWith (e : ℕ × ℕ) : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ cycleFrames ++ delimit (bitEncode e)

-- The extra reverse arc is allowed in the input but need not be selected.
example : verify (cycleWith (1, 0), cycleFrames) = true := by decide

-- The witness can use the canonical encoding of 1 → 2 even when the input does not.
example : verify (cycleWith (1, 0),
    bitEncode ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ))) = true := by decide

-- A second 1 → 2 encoded canonically is still a repeated arc.
example : verify (cycleWith (1, 2), cycleFrames) = false := by decide

-- Distinct sources and targets alone would allow this two-cycle.
example : verify (bitEncode ((2, [(0, 1), (1, 0)]) : PartitionIntoHamiltonianSubgraphsInstance),
    bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) = false := by decide

end CSLibExtTest.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsMemNP
