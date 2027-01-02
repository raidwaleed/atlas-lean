/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCostHardness
import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests of the fixed-cost internal macro compression reduction -/

namespace CSLibExtTest.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost

open MetaMathlibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The hardness and membership results use the same decision problem for each cost.
example (h : ℕ) (hh : 2 ≤ h) :
    Cslib.Complexity.NPComplete (internalMacroDataCompressionFixedPointerCostDec h) :=
  Cslib.Complexity.NPComplete.mk (internalMacroDataCompressionFixedPointerCost_mem_NP h hh)
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      (satDec_polyManyOneRed_internalMacroDataCompressionFixedPointerCost h hh))

-- At the smallest allowed cost one map separates empty conjunctions from malformed inputs.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    internalMacroDataCompressionFixedPointerCostDec 2 (f (encodeCNF [])) = true ∧
    internalMacroDataCompressionFixedPointerCostDec 2 (f [true]) = false := by
  obtain ⟨f, hp, he⟩ := satDec_polyManyOneRed_internalMacroDataCompressionFixedPointerCost 2 le_rfl
  refine ⟨f, hp, ?_⟩
  rw [← he, ← he, satDec_encodeCNF]
  exact ⟨⟨fun _ => false, by simp⟩, satDec_of_decodeCNF_eq_none rfl⟩

end CSLibExtTest.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
