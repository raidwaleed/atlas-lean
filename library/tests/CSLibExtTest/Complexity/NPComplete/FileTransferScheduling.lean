/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FileTransferScheduling
import CSLibExt.Complexity.NPComplete.FileTransferSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests of the reduction from SAT to FILE TRANSFER SCHEDULING

The reduction accepts the empty formula and rejects an empty clause and an undecodable bit
string. The file transfer instance of the empty formula decodes to a well-formed instance with a
schedule. With membership in NP, the reduction gives NP-completeness.
-/

namespace CSLibExtTest.Complexity.NPComplete.FileTransferScheduling

open Cslib.CookLevin
open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling

private theorem accepts_empty_formula : satDec (encodeCNF []) = true := by
  have h : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  exact ite_eq_left h

private theorem rejects_empty_clause : satDec (encodeCNF [[]]) = false := by
  have hn : ¬ IsSATEncoded (encodeCNF [[]]) := by
    rintro ⟨φ, he, hv⟩
    have heq := encodeCNF_injective he
    subst φ
    simp [CNFSat] at hv
  simp [satDec, SATLang, hn]

private theorem rejects_undecodable : satDec [] = false := by
  have hn : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, -⟩
    have hd : decodeCNF [] = none := rfl
    rw [← he, decodeCNF_encodeCNF] at hd
    contradiction
  simp [satDec, SATLang, hn]

-- One polynomial-time map gives a yes-instance and two no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    fileTransferSchedulingDec (f (encodeCNF [])) = true ∧
    fileTransferSchedulingDec (f (encodeCNF [[]])) = false ∧
    fileTransferSchedulingDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_fileTransferScheduling
  exact ⟨f, hf, (h _).symm.trans accepts_empty_formula, (h _).symm.trans rejects_empty_clause,
    (h _).symm.trans rejects_undecodable⟩

-- A satisfiable formula is sent to the code of a well-formed instance that has a schedule.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∃ i : FileTransferSchedulingInstance, bitDecode (f (encodeCNF [])) = some i ∧
      WellFormed i ∧ FileTransferSchedulingFeasible i := by
  classical
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_fileTransferScheduling
  have hyes := (h _).symm.trans accepts_empty_formula
  refine ⟨f, hf, ?_⟩
  unfold fileTransferSchedulingDec at hyes
  split at hyes
  · next i hi => exact ⟨i, hi, of_decide_eq_true hyes⟩
  · contradiction

-- The reduction is the hardness half of NP-completeness.
example : Cslib.Complexity.NPComplete fileTransferSchedulingDec :=
  Cslib.Complexity.NPComplete.mk fileTransferScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_fileTransferScheduling)

end CSLibExtTest.Complexity.NPComplete.FileTransferScheduling
