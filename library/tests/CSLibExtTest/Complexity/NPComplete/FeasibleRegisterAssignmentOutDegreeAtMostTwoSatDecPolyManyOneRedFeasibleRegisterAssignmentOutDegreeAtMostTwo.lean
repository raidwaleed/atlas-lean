/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwoSatDecPolyManyOneRedFeasibleRegisterAssignmentOutDegreeAtMostTwo
import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwoNPComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to FEASIBLE REGISTER ASSIGNMENT with out-degree at most 2

The examples show the following.
* A single polynomial-time many-one reduction from SAT maps the CNF formula with the two unit
  clauses `[(n, a)]` and `[(n, b)]` to a yes-instance exactly when `a = b`, and maps the bit
  string `[true]` to a no-instance.
* The instance with no vertices, no arcs and an empty register assignment is a no-instance for the
  bound `K = 0` and a yes-instance for `K = 1`.
* FEASIBLE REGISTER ASSIGNMENT for out-degree at most 2 is NP-complete.
-/

namespace CSLibExtTest.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo

-- One reduction from SAT: two unit clauses on one variable, and the bit string `[true]`.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = feasibleRegisterAssignmentOutDegreeAtMostTwoDec (f x)) ∧
    (∀ (n : ℕ) (a b : Bool), feasibleRegisterAssignmentOutDegreeAtMostTwoDec
      (f (encodeCNF [[(n, a)], [(n, b)]])) = true ↔ a = b) ∧
    feasibleRegisterAssignmentOutDegreeAtMostTwoDec (f [true]) = false := by
  obtain ⟨f, htime, hdec⟩ := satDec_polyManyOneRed_feasibleRegisterAssignmentOutDegreeAtMostTwo
  refine ⟨f, htime, hdec, ?_, ?_⟩
  · intro n a b
    rw [← hdec, satDec_encodeCNF]
    constructor
    · rintro ⟨v, hv⟩
      have ha : v n = a := by simpa using hv [(n, a)] (by simp)
      have hb : v n = b := by simpa using hv [(n, b)] (by simp)
      exact ha.symm.trans hb
    · rintro rfl
      exact ⟨fun _ => a, by simp⟩
  · rw [← hdec]
    exact satDec_of_decodeCNF_eq_none rfl

-- The empty instance with bound `K = 0` is a no-instance.
example : feasibleRegisterAssignmentOutDegreeAtMostTwoDec
    (bitEncode ((0, [], 0, []) : FeasibleRegisterAssignment.FeasibleRegisterAssignmentInstance)) =
      false := by
  simp [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, bitDecode_bitEncode, WellFormed,
    FeasibleRegisterAssignment.WellFormed, RegisterSufficiency.WellFormed,
    FeasibleRegisterAssignment.toRegisterSufficiency]

-- The empty instance with bound `K = 1` is a yes-instance.
example : feasibleRegisterAssignmentOutDegreeAtMostTwoDec
    (bitEncode ((0, [], 1, []) : FeasibleRegisterAssignment.FeasibleRegisterAssignmentInstance)) =
      true := by
  simp only [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨List.nodup_nil, fun a ha => by simp [FeasibleRegisterAssignment.toRegisterSufficiency]
    at ha, fun v => v.elim0, by simp [FeasibleRegisterAssignment.toRegisterSufficiency]⟩, rfl,
    by simp⟩, fun v => v.elim0⟩, ⟨1, fun _ => ∅, by simp, rfl, fun u => u.elim0, fun k => k.elim0,
    fun k _ u hu => by simp at hu⟩⟩

-- FEASIBLE REGISTER ASSIGNMENT for out-degree at most 2 is NP-complete.
example : Cslib.Complexity.NPComplete feasibleRegisterAssignmentOutDegreeAtMostTwoDec :=
  feasibleRegisterAssignmentOutDegreeAtMostTwo_npComplete

end CSLibExtTest.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo
