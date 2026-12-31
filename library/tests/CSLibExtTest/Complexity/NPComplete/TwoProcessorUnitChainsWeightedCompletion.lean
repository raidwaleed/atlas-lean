/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletion
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction to `P2|pᵢ = 1; chains|∑wᵢCᵢ`
-/

open Cslib.Complexity
open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime
  (TwoProcessorTreePrecedenceCompletionTimeInstance
    TwoProcessorTreePrecedenceCompletionTimeFeasible)
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletion

-- Membership in NP and the reduction from SAT are about the same decision problem, so together
-- they give NP-completeness.
example : NPComplete twoProcessorUnitChainsWeightedCompletionDec :=
  NPComplete.mk twoProcessorUnitChainsWeightedCompletion_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_twoProcessorUnitChainsWeightedCompletion)

-- The reduction sends every string accepted by SAT to the encoding of a well-formed instance with
-- a schedule within the bound, and no other string to such an encoding.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = true ↔
      ∃ i : TwoProcessorTreePrecedenceCompletionTimeInstance, bitDecode (f x) = some i ∧
        WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorUnitChainsWeightedCompletion
  refine ⟨f, hf, fun x => ?_⟩
  rw [h, twoProcessorUnitChainsWeightedCompletionDec]
  cases bitDecode (α := TwoProcessorTreePrecedenceCompletionTimeInstance) (f x) <;> simp
