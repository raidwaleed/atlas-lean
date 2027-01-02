/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistoriesSatDecPolyManyOneRedSerializabilityOfDatabaseHistories
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Data.List.Permutation

/-! # Decision tests for serializability of database histories -/

namespace CSLibExtTest.Complexity.NPComplete
namespace SerializabilityOfDatabaseHistoriesSatDecPolyManyOneRedSerializabilityOfDatabaseHistories

open MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

private abbrev instanceWith (ops : List (ℕ × Bool)) : SerializabilityOfDatabaseHistoriesInstance :=
  (2, [([1], [0]), ([0], [1])], ops)

private abbrev firstThenSecond : List (ℕ × Bool) :=
  [(0, false), (0, true), (1, false), (1, true)]

private abbrev secondThenFirst : List (ℕ × Bool) :=
  [(1, false), (1, true), (0, false), (0, true)]

private abbrev simultaneousReads : List (ℕ × Bool) :=
  [(0, false), (1, false), (0, true), (1, true)]

-- Both transactions write values observed by the final reader. In this serial order the second
-- transaction reads the first transaction's write.
example : serializabilityOfDatabaseHistoriesDec (bitEncode (instanceWith firstThenSecond)) =
    true := by
  simp only [serializabilityOfDatabaseHistoriesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed IsHistory numTxns; decide, firstThenSecond, ?_, ?_, ?_, ?_⟩
  · unfold IsHistory numTxns
    decide
  · unfold IsSerial numTxns
    decide
  · exact fun _ => Iff.rfl
  · exact fun _ _ _ _ => Iff.rfl

-- Both initial reads must be preserved because both transactions are live. Either possible
-- serial order makes the later reader observe the earlier writer.
private theorem simultaneousReads_infeasible :
    ¬ SerializabilityOfDatabaseHistoriesFeasible (instanceWith simultaneousReads) := by
  rintro ⟨h, ⟨hn, hlen, hbound, _⟩, hs, _, he⟩
  have hsub : h ⊆ firstThenSecond := by
    rintro ⟨t, b⟩ ht
    have hb : t < 2 := hbound _ ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl <;> cases b <;> simp
  have hp : h.Perm firstThenSecond :=
    (List.subperm_of_subset hn hsub).perm_of_length_le (by rw [hlen]; decide)
  have hclass : ∀ h' ∈ firstThenSecond.permutations', IsSerial 2 h' →
      h' = firstThenSecond ∨ h' = secondThenFirst := by
    unfold IsSerial
    decide
  have alive (t : ℕ) (ht : t = 0 ∨ t = 1) : Live (instanceWith simultaneousReads)
      simultaneousReads t := by
    rcases ht with rfl | rfl
    · exact Relation.ReflTransGen.single ⟨0, by unfold ReadsFrom; decide⟩
    · exact Relation.ReflTransGen.single ⟨1, by unfold ReadsFrom; decide⟩
  rcases hclass h (List.mem_permutations'.mpr hp) hs with rfl | rfl
  · have hr : ReadsFrom (instanceWith simultaneousReads) simultaneousReads 1 2 0 := by
      unfold ReadsFrom
      decide
    exact (by unfold ReadsFrom; decide : ¬ ReadsFrom (instanceWith simultaneousReads)
      firstThenSecond 1 2 0) ((he 1 2 0 (alive 1 (Or.inr rfl))).mp hr)
  · have hr : ReadsFrom (instanceWith simultaneousReads) simultaneousReads 0 2 1 := by
      unfold ReadsFrom
      decide
    exact (by unfold ReadsFrom; decide : ¬ ReadsFrom (instanceWith simultaneousReads)
      secondThenFirst 0 2 1) ((he 0 2 1 (alive 0 (Or.inl rfl))).mp hr)

example : WellFormed (instanceWith simultaneousReads) ∧
    serializabilityOfDatabaseHistoriesDec (bitEncode (instanceWith simultaneousReads)) =
      false := by
  refine ⟨by unfold WellFormed IsHistory numTxns; decide, ?_⟩
  simp [serializabilityOfDatabaseHistoriesDec, bitDecode_bitEncode, simultaneousReads_infeasible]

open Cslib.CookLevin (satDec encodeCNF)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)

-- A single reduction accepts the image of a satisfiable two-literal clause and rejects the
-- image of two unit clauses that require opposite values of the same variable.
example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
      serializabilityOfDatabaseHistoriesDec (reduce (encodeCNF [[(0, true), (1, false)]])) = true ∧
      serializabilityOfDatabaseHistoriesDec
        (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨reduce, htime, hcorrect⟩ := satDec_polyManyOneRed_serializabilityOfDatabaseHistories
  refine ⟨reduce, htime, ?_, ?_⟩
  · rw [← hcorrect, satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    simp only [List.mem_singleton] at hc
    subst c
    exact ⟨0, true, by simp, rfl⟩
  · rw [← hcorrect, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, hb⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hy, hc⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    exact Bool.noConfusion (hb.symm.trans hc)

end SerializabilityOfDatabaseHistoriesSatDecPolyManyOneRedSerializabilityOfDatabaseHistories
end CSLibExtTest.Complexity.NPComplete
