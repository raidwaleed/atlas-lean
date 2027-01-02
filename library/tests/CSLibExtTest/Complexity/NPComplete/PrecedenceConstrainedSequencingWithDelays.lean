/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Satisfiable, unsatisfiable and malformed inputs to the reduction to sequencing with delays
-/

namespace CSLibExtTest.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays
open MetaMathlibExt.BitstringEncoding (bitDecode)
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- One reduction accepts `(x₀ ∨ x₁) ∧ ¬x₀` and rejects `x₀ ∧ ¬x₀` and an undecodable input. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    precedenceConstrainedSequencingWithDelaysDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    precedenceConstrainedSequencingWithDelaysDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    precedenceConstrainedSequencingWithDelaysDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_precedenceConstrainedSequencingWithDelays
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 1), fun C hC => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    obtain ⟨x, b, hx, he⟩ := ha [(0, true)] (by simp)
    obtain ⟨y, c, hy, hf⟩ := ha [(0, false)] (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hx)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hy)
    rw [he] at hf
    contradiction
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

/-- The reduction maps exactly the satisfiable inputs to encodings of well-formed instances that
have a schedule. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧ ∀ x,
    satDec x = true ↔ ∃ i : PrecedenceConstrainedSequencingWithDelaysInstance,
      bitDecode (f x) = some i ∧ WellFormed i ∧
        PrecedenceConstrainedSequencingWithDelaysFeasible i := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_precedenceConstrainedSequencingWithDelays
  refine ⟨f, hf, fun x => ?_⟩
  rw [h, precedenceConstrainedSequencingWithDelaysDec]
  cases bitDecode (α := PrecedenceConstrainedSequencingWithDelaysInstance) (f x) <;> simp

/-- With the Cook–Levin theorem, the reduction makes sequencing with delays NP-hard. -/
example : Cslib.Complexity.NPHard precedenceConstrainedSequencingWithDelaysDec :=
  .of_polyManyOneRed Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_precedenceConstrainedSequencingWithDelays

end CSLibExtTest.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays
