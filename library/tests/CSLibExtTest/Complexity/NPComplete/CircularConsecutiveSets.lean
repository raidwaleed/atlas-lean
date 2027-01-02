/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CircularConsecutiveSets
import CSLibExt.Complexity.NPComplete.CircularConsecutiveSetsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduces to CIRCULAR CONSECUTIVE SETS: tests

Tests in this file:

1. Type check of `satDec_polyManyOneRed_circularConsecutiveSets`.
2. Combining the reduction with `satDec_npHard` and `circularConsecutiveSets_mem_NP` yields
   `Cslib.Complexity.NPComplete circularConsecutiveSetsDec`.
3. A single polynomial-time map `f` from the reduction sends:
   * the empty formula `encodeCNF []` to a yes-instance;
   * a single empty clause `encodeCNF [[]]` to a no-instance;
   * a satisfiable unit clause `encodeCNF [[(0, true)]]` to a yes-instance;
   * contradictory unit clauses `encodeCNF [[(0, true)], [(0, false)]]` to a no-instance;
   * the malformed bit strings `[]` and `[true]` to no-instances.
4. The target problem has a yes-instance whose block crosses the end of the word, and
   no-instances: a bound that is too small, a bound equal to `0`, and a symbol outside the
   alphabet.
-/

namespace CSLibExtTest.Complexity.NPComplete.CircularConsecutiveSets

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets

-- 1. Type check of the reduction theorem.
example : Cslib.Complexity.PolyManyOneRed satDec circularConsecutiveSetsDec :=
  satDec_polyManyOneRed_circularConsecutiveSets

-- 2. Combining the reduction with Cook-Levin hardness and NP membership gives NP-completeness.
example : Cslib.Complexity.NPComplete circularConsecutiveSetsDec :=
  ⟨circularConsecutiveSets_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_circularConsecutiveSets⟩

-- 3. Boundary and malformed SAT inputs preserved by the reduction map.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    circularConsecutiveSetsDec (f (encodeCNF [])) = true ∧
    circularConsecutiveSetsDec (f (encodeCNF [[]])) = false ∧
    circularConsecutiveSetsDec (f (encodeCNF [[(0, true)]])) = true ∧
    circularConsecutiveSetsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    circularConsecutiveSetsDec (f []) = false ∧
    circularConsecutiveSetsDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_circularConsecutiveSets
  refine ⟨f, hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hf, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← hf, Bool.eq_false_iff]
    intro h
    have := (satDec_encodeCNF [[]]).mp h
    simp [CNFSat] at this
  · rw [← hf, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← hf, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF [[(0, true)], [(0, false)]]).mp h
    simp at hv
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none rfl
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none rfl

-- 4. The three pairs of symbols of `0 1 2` are blocks of `0 1 2 0 1 2`; `{0, 2}` crosses the end.
example : circularConsecutiveSetsDec
    (bitEncode ((3, [[0, 1], [1, 2], [0, 2]], 3) : CircularConsecutiveSetsInstance)) = true := by
  simp only [circularConsecutiveSetsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide⟩, [0, 1, 2], by decide, by decide, fun S hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl
  · exact ⟨[0, 1], by decide, by decide⟩
  · exact ⟨[1, 2], by decide, by decide⟩
  · exact ⟨[2, 0], by decide, by decide⟩

-- A word of length at most `1` has no block with the two symbols `0` and `1`.
example : circularConsecutiveSetsDec
    (bitEncode ((2, [[0, 1]], 1) : CircularConsecutiveSetsInstance)) = false := by
  simp only [circularConsecutiveSetsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, w, hl, -, hw⟩
  obtain ⟨b, hb, hp⟩ := hw [0, 1] (by simp)
  have h0 : 0 ∈ w := by simpa using hb.subset (hp.mem_iff.2 (by simp : (0 : ℕ) ∈ [0, 1]))
  have h1 : 1 ∈ w := by simpa using hb.subset (hp.mem_iff.2 (by simp : (1 : ℕ) ∈ [0, 1]))
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (le_antisymm hl (List.length_pos_of_mem h0))
  simp only [List.mem_singleton] at h0 h1
  omega

-- The bound must be positive and the subsets must use symbols of the alphabet.
example : circularConsecutiveSetsDec
    (bitEncode ((1, [], 0) : CircularConsecutiveSetsInstance)) = false := by
  simp [circularConsecutiveSetsDec, bitDecode_bitEncode, WellFormed]

example : circularConsecutiveSetsDec
    (bitEncode ((1, [[1]], 1) : CircularConsecutiveSetsInstance)) = false := by
  simp [circularConsecutiveSetsDec, bitDecode_bitEncode, WellFormed]

end CSLibExtTest.Complexity.NPComplete.CircularConsecutiveSets
