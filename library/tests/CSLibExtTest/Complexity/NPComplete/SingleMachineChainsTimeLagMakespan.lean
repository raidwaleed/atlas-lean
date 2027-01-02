/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan
import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests of the reduction from SAT to `1|chains(l)|Cmax`

The reduction is run on satisfiable, unsatisfiable and undecodable inputs, and combined with
membership in NP.
-/

namespace CSLibExtTest.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan

/-- One polynomial-time map sends the encodings of the empty formula and of the formula `x₀` to
yes-instances, and the encodings of `x₀ ∧ ¬x₀` and of the empty clause, and the empty string, which
encodes no formula, to no-instances. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    singleMachineChainsTimeLagMakespanDec (f (encodeCNF [])) = true ∧
    singleMachineChainsTimeLagMakespanDec (f (encodeCNF [[(0, true)]])) = true ∧
    singleMachineChainsTimeLagMakespanDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    singleMachineChainsTimeLagMakespanDec (f (encodeCNF [[]])) = false ∧
    singleMachineChainsTimeLagMakespanDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_singleMachineChainsTimeLagMakespan
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by rfl)

/-- The formula `x₀` is sent to the encoding of a well-formed instance that has a schedule. -/
example : ∃ (f : List Bool → List Bool) (i : SingleMachineChainsTimeLagMakespanInstance),
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      bitDecode (f (encodeCNF [[(0, true)]])) = some i ∧
      WellFormed i ∧ SingleMachineChainsTimeLagMakespanFeasible i := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_singleMachineChainsTimeLagMakespan
  have yes : singleMachineChainsTimeLagMakespanDec (f (encodeCNF [[(0, true)]])) = true := by
    rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  unfold singleMachineChainsTimeLagMakespanDec at yes
  split at yes
  · next i hi => exact ⟨f, i, hf, hi, by simpa only [decide_eq_true_eq] using yes⟩
  · exact absurd yes Bool.false_ne_true

/-- With membership in NP, the reduction makes `1|chains(l)|Cmax` NP-complete. -/
example : Cslib.Complexity.NPComplete singleMachineChainsTimeLagMakespanDec :=
  Cslib.Complexity.NPComplete.mk singleMachineChainsTimeLagMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_singleMachineChainsTimeLagMakespan)

end CSLibExtTest.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan
