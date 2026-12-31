/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation
import CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the reduction from SAT to BOYCE-CODD NORMAL FORM VIOLATION

* The target problem accepts and rejects explicit well-formed instances, so it is not constant. The
  two instances are the ones that the formulas `x` and `x ∧ ¬x` suggest: the names `0` and `1` are
  the literals `¬x` and `x`, the next names are the clauses, and the last two are the goal of the
  clauses and an attribute that only opposite literals derive.
* The reduction sends a satisfiable formula to a yes-instance, and an unsatisfiable formula and a
  bit string that encodes no formula to no-instances.
* With membership in NP, the reduction gives NP-completeness.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoyceCoddNormalFormViolation

open Cslib.CookLevin MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation

/-- The formula `x`: the set `{1}` derives `2` and `3`, but not `4`. -/
private def satisfiable : BoyceCoddNormalFormViolationInstance :=
  (5, [([1, 0], [3, 4, 1]), ([1], [2]), ([2], [3])], [3, 4, 1])

/-- The formula `x ∧ ¬x`: the only set of literals that derives both `2` and `3` is `{0, 1}`, which
derives everything. -/
private def unsatisfiable : BoyceCoddNormalFormViolationInstance :=
  (6, [([1, 0], [4, 5, 1, 0]), ([0, 1], [4, 5, 1, 0]), ([1], [2]), ([0], [3]), ([2, 3], [4])],
    [4, 5, 1, 0])

example : boyceCoddNormalFormViolationDec (bitEncode satisfiable) = true := by
  simp only [boyceCoddNormalFormViolationDec, bitDecode_bitEncode, decide_eq_true_eq]
  unfold WellFormed BoyceCoddNormalFormViolationFeasible
  decide +kernel

example : boyceCoddNormalFormViolationDec (bitEncode unsatisfiable) = false := by
  simp only [boyceCoddNormalFormViolationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  unfold WellFormed BoyceCoddNormalFormViolationFeasible
  decide +kernel

-- The rejection above is due to the normal form: the instance is well formed.
example : WellFormed unsatisfiable := by
  unfold WellFormed
  decide

-- One polynomial-time map sends `x` to a yes-instance, and `x ∧ ¬x`, the empty clause and a
-- truncated encoding to no-instances.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    boyceCoddNormalFormViolationDec (f (encodeCNF [[(0, true)]])) = true ∧
    boyceCoddNormalFormViolationDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    boyceCoddNormalFormViolationDec (f (encodeCNF [[]])) = false ∧
    boyceCoddNormalFormViolationDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_boyceCoddNormalFormViolation
  have hsat := Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, hsat]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, hsat]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h, ← Bool.not_eq_true, hsat]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

example : Cslib.Complexity.NPComplete boyceCoddNormalFormViolationDec :=
  Cslib.Complexity.NPComplete.mk boyceCoddNormalFormViolation_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_boyceCoddNormalFormViolation)

end CSLibExtTest.Complexity.NPComplete.BoyceCoddNormalFormViolation
