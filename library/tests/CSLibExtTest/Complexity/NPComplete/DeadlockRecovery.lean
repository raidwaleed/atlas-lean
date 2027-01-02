/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DeadlockRecovery
import CSLibExt.Complexity.NPComplete.DeadlockRecoveryMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to DEADLOCK RECOVERY

The reduction and the existing verifier together give NP-completeness. The images of a satisfiable
formula and of an inconsistent one are decided by the recovery question itself, and an undecodable
input is sent to a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.DeadlockRecovery

open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery
open Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

/-- DEADLOCK RECOVERY is NP-complete. -/
example : NPComplete deadlockRecoveryDec :=
  NPComplete.mk deadlockRecovery_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_deadlockRecovery)

private theorem satisfiable_example : CNFSat [[(0, true), (1, false)], [(1, true)]] :=
  ⟨fun _ => true, by simp⟩

private theorem inconsistent_example : ¬ CNFSat [[(0, true)], [(0, false)]] := by
  rintro ⟨v, hv⟩
  simp at hv

/-- A yes-instance is the encoding of a well-formed instance from which one can recover. -/
private theorem exists_of_dec {x : List Bool} (h : deadlockRecoveryDec x = true) :
    ∃ i : DeadlockRecoveryInstance,
      bitDecode x = some i ∧ WellFormed i ∧ DeadlockRecoveryFeasible i := by
  unfold deadlockRecoveryDec at h
  split at h
  next i hi => exact ⟨i, hi, by simpa using h⟩
  next => cases h

/-- One polynomial-time map sends `(x₀ ∨ ¬x₁) ∧ x₁` to a well-formed instance from which one can
recover, and sends both `x₀ ∧ ¬x₀` and the undecodable empty input to no-instances. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∃ i : DeadlockRecoveryInstance,
      bitDecode (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = some i ∧
        WellFormed i ∧ DeadlockRecoveryFeasible i) ∧
    deadlockRecoveryDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    deadlockRecoveryDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_deadlockRecovery
  refine ⟨f, hf, exists_of_dec ?_, ?_, ?_⟩
  · rw [← he]
    exact (satDec_encodeCNF _).mpr satisfiable_example
  · rw [← he, Bool.eq_false_iff]
    exact fun h => inconsistent_example ((satDec_encodeCNF _).mp h)
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl

/-- The formula without clauses goes to a yes-instance, and an empty clause to a no-instance. -/
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    deadlockRecoveryDec (f (encodeCNF [])) = true ∧
    deadlockRecoveryDec (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_deadlockRecovery
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← he]
    exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    simp at hv

end CSLibExtTest.Complexity.NPComplete.DeadlockRecovery
