/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DegreeConstrainedSubgraphSatDecPolyManyOneRedDegreeConstrainedSubgraph
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for SAT reducing to degree-constrained subgraph -/

namespace CSLibExtTest.Complexity.NPComplete
namespace DegreeConstrainedSubgraphSatDecPolyManyOneRedDegreeConstrainedSubgraph

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSubgraph

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false)], [(1, true)]]

private def contradictory : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

/-- A single reduction accepts a two-variable formula, rejects it when the last unit clause is
negated, and rejects a truncated CNF encoding. -/
example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      degreeConstrainedSubgraphDec (f (encodeCNF satisfiable)) = true ∧
      degreeConstrainedSubgraphDec (f (encodeCNF contradictory)) = false ∧
      degreeConstrainedSubgraphDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_degreeConstrainedSubgraph
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun x => decide (x = 1), ?_⟩
    intro C hC
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact ⟨1, true, by simp, by decide⟩
    · exact ⟨0, false, by simp, by decide⟩
    · exact ⟨1, true, by simp, by decide⟩
  · rw [← h, Bool.eq_false_iff]
    intro he
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp he
    have h0 : v 0 = false := by simpa using hv [(0, false)] (by simp [contradictory])
    have h1 : v 1 = false := by simpa using hv [(1, false)] (by simp [contradictory])
    obtain ⟨x, b, hm, he⟩ := hv [(0, true), (1, true)] (by simp [contradictory])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end DegreeConstrainedSubgraphSatDecPolyManyOneRedDegreeConstrainedSubgraph
end CSLibExtTest.Complexity.NPComplete
