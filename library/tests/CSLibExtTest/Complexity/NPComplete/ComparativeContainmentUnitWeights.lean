/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ComparativeContainmentUnitWeights
import CSLibExt.Complexity.NPComplete.ComparativeContainmentUnitWeightsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to COMPARATIVE CONTAINMENT with unit weights

The reduction sends a satisfiable formula to a yes-instance, and an inconsistent formula and an
undecodable input to no-instances. Every yes-instance it produces decodes to an instance in which
all weights are 1. With membership in NP it gives NP-completeness.
-/

namespace CSLibExtTest.Complexity.NPComplete.ComparativeContainmentUnitWeights

open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.ComparativeContainmentUnitWeights
open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

private theorem satisfiable_example : CNFSat [[(0, true), (1, false)], [(1, true)]] := by
  refine ⟨fun _ => true, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem inconsistent_example : ¬ CNFSat [[(0, true)], [(0, false)]] := by
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hm, ht⟩ := hv [(0, true)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨x, b, hm, hf⟩ := hv [(0, false)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  rw [ht] at hf
  cases hf

/-- The reduction accepts a satisfiable formula and rejects an inconsistent formula and the empty
bit string, which encodes no formula. -/
example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      comparativeContainmentUnitWeightsDec
        (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
      comparativeContainmentUnitWeightsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      comparativeContainmentUnitWeightsDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_comparativeContainmentUnitWeights
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he]
    exact (satDec_encodeCNF _).mpr satisfiable_example
  · rw [← he, Bool.eq_false_iff]
    exact fun h => inconsistent_example ((satDec_encodeCNF _).mp h)
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl

/-- A formula is satisfiable exactly when its image is a feasible instance with unit weights. -/
example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧ ∀ φ : CNF, CNFSat φ ↔
      ∃ i : ComparativeContainmentUnitWeightsInstance, bitDecode (f (encodeCNF φ)) = some i ∧
        (∀ T ∈ i.2.1 ++ i.2.2, T.2 = 1) ∧ WellFormed i ∧
          ComparativeContainmentUnitWeightsFeasible i := by
  classical
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_comparativeContainmentUnitWeights
  refine ⟨f, hf, fun φ => ?_⟩
  rw [← satDec_encodeCNF, he]
  unfold comparativeContainmentUnitWeightsDec
  cases bitDecode (α := ComparativeContainmentUnitWeightsInstance) (f (encodeCNF φ)) with
  | none => simp
  | some i =>
    refine decide_eq_true_iff.trans ⟨fun h => ⟨i, rfl, fun T hT => ?_, h⟩, ?_⟩
    · exact (List.mem_append.mp hT).elim (h.1.2.1 T) (h.1.2.2 T)
    · rintro ⟨j, hj, -, h⟩
      exact Option.some.inj hj ▸ h

/-- COMPARATIVE CONTAINMENT with unit weights is NP-complete. -/
example : Cslib.Complexity.NPComplete comparativeContainmentUnitWeightsDec :=
  .mk comparativeContainmentUnitWeights_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_comparativeContainmentUnitWeights)

end CSLibExtTest.Complexity.NPComplete.ComparativeContainmentUnitWeights
