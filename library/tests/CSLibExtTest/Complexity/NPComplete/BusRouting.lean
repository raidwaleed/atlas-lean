/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BusRouting
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the reduction from SAT to BUS ROUTING -/

namespace CSLibExtTest.Complexity.NPComplete.BusRouting

open Cslib.Complexity Cslib.CookLevin
open Cslib.Logic.LegacyPL (CNF CNFSat)
open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open MetaMathlibExt.Complexity.NPComplete.BusRouting

-- Together with membership in NP, the reduction gives NP-completeness.
example : NPComplete busRoutingDec :=
  ⟨busRouting_mem_NP, .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_busRouting⟩

private theorem satDec_iff (x : List Bool) : satDec x = true ↔ IsSATEncoded x := by
  by_cases h : x ∈ SATLang
  · exact iff_of_true (by simp [satDec, h]) h
  · exact iff_of_false (by simp [satDec, h]) h

private theorem satDec_encodeCNF (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ :=
  (satDec_iff _).trans
    ⟨fun ⟨_, h, hs⟩ => encodeCNF_injective h ▸ hs, fun h => ⟨φ, rfl, h⟩⟩

-- One polynomial-time map sends `x₀ ∧ (¬x₀ ∨ x₁)` to a yes-instance, and `x₀ ∧ ¬x₀`, a formula with
-- an empty clause and the empty string, which encodes no formula, to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    busRoutingDec (f (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
    busRoutingDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    busRoutingDec (f (encodeCNF [[(0, true)], []])) = false ∧
    busRoutingDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_busRouting
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · refine Bool.eq_false_iff.mpr (mt (satDec_encodeCNF _).mp ?_)
    simp [CNFSat]
  · refine Bool.eq_false_iff.mpr (mt (satDec_encodeCNF _).mp ?_)
    simp [CNFSat]
  · refine Bool.eq_false_iff.mpr fun hs => ?_
    obtain ⟨φ, hφ, -⟩ := (satDec_iff _).mp hs
    have := congrArg List.length hφ
    simp [encodeCNF_length] at this

-- A formula is satisfiable exactly when its image decodes to a well-formed instance with a path
-- whose closure reaches the bound.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ φ : CNF, CNFSat φ ↔
    ∃ i, bitDecode (f (encodeCNF φ)) = some i ∧ WellFormed i ∧ BusRoutingFeasible i := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_busRouting
  refine ⟨f, hf, fun φ => ?_⟩
  rw [← satDec_encodeCNF, h, busRoutingDec]
  cases bitDecode (α := BusRoutingInstance) (f (encodeCNF φ)) <;> simp

end CSLibExtTest.Complexity.NPComplete.BusRouting
