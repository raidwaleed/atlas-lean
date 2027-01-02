/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CosineProductIntegrationPartitionDecPolyManyOneRedCosineProductIntegrationNonzero
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

/-!
Tests of the polynomial-time many-one reduction from PARTITION to COSINE PRODUCT INTEGRATION
(nonzero form).

* The polynomial-time many-one reduction transfers NP-hardness from PARTITION.
* There is a polynomial-time many-one map `f` from PARTITION to COSINE PRODUCT INTEGRATION
  (nonzero form) preserving the answer on every bit string. Its images of the encoded empty list
  and of the encoded list `[1]` are respectively a yes and a no instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration

open MetaMathlibExt.BitstringEncoding (bitEncode)

-- The public polynomial-time many-one reduction transfers NP-hardness from PARTITION.
example : Cslib.Complexity.NPHard cosineProductIntegrationNonzeroDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
    partitionDec_polyManyOneRed_cosineProductIntegrationNonzero

-- One polynomial-time many-one map, with the two answers true, false.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    (∀ x, Partition.partitionDec x = cosineProductIntegrationNonzeroDec (f x)) ∧
    cosineProductIntegrationNonzeroDec (f (bitEncode ([] : List ℕ))) = true ∧
    cosineProductIntegrationNonzeroDec (f (bitEncode [1])) = false := by
  obtain ⟨f, hf, h⟩ := partitionDec_polyManyOneRed_cosineProductIntegrationNonzero
  refine ⟨f, hf, h, ?_, ?_⟩
  · rw [← h]
    exact (Partition.partitionDec_bitEncode []).mpr ⟨[], List.Sublist.slnil, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
    rintro ⟨s, hs, he⟩
    rcases List.sublist_singleton.mp hs with rfl | rfl <;> simp at he

end MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration
