/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThreeSatDecPolyManyOneRedMinimumCutLinearArrangementPlanarMaxDegreeThree
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Consequences

/-!
# Tests for the reduction from SAT to cutwidth on planar graphs of maximum degree 3

The reduction makes MINIMUM CUT LINEAR ARRANGEMENT on planar graphs of maximum degree 3 NP-hard.
On the satisfiable formula `x₀` it gives a yes-instance and on the unsatisfiable formula `x₀ ∧ ¬x₀`
a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThreeSatDecPolyManyOneRedMinimumCutLinearArrangementPlanarMaxDegreeThree

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
open Cslib.Complexity Cslib.CookLevin Cslib.Logic.LegacyPL

example : PolyManyOneRed satDec minimumCutLinearArrangementPlanarMaxDegreeThreeDec :=
  satDec_polyManyOneRed_minimumCutLinearArrangementPlanarMaxDegreeThree

/-- The problem is NP-hard: every problem in NP reduces to it, through SAT. -/
theorem npHard : NPHard minimumCutLinearArrangementPlanarMaxDegreeThreeDec :=
  NPHard.of_polyManyOneRed (fun A hA => CookLevin.Hardness.satDec_npHard A hA)
    satDec_polyManyOneRed_minimumCutLinearArrangementPlanarMaxDegreeThree

-- A polynomial-time decision procedure for the problem would put NP in P.
example (h : minimumCutLinearArrangementPlanarMaxDegreeThreeDec ∈ P) : NP ⊆ P :=
  npHard.NP_subset_P h

-- SAT on the encoding of a formula is its satisfiability.
private theorem satDec_encodeCNF (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  unfold satDec
  constructor
  · intro h
    by_cases hm : encodeCNF φ ∈ SATLang
    · obtain ⟨ψ, he, hs⟩ := hm
      rwa [encodeCNF_injective he] at hs
    · simp [hm] at h
  · intro h
    have hm : encodeCNF φ ∈ SATLang := ⟨φ, rfl, h⟩
    simp [hm]

-- The formula `x₀` is satisfiable and `x₀ ∧ ¬x₀` is not.
private theorem sat_x0 : CNFSat [[(0, true)]] := ⟨fun _ => true, by simp⟩

private theorem unsat_x0_not_x0 : ¬CNFSat [[(0, true)], [(0, false)]] := by
  rintro ⟨v, hv⟩
  obtain ⟨x, b, hx, hb⟩ := hv [(0, true)] (by simp)
  obtain ⟨y, c, hy, hc⟩ := hv [(0, false)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := hy
  rw [hb] at hc
  exact Bool.noConfusion hc

-- The reduction sends `x₀` to a yes-instance and `x₀ ∧ ¬x₀` to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    minimumCutLinearArrangementPlanarMaxDegreeThreeDec (f (encodeCNF [[(0, true)]])) = true ∧
    minimumCutLinearArrangementPlanarMaxDegreeThreeDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false := by
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_minimumCutLinearArrangementPlanarMaxDegreeThree
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← hred, satDec_encodeCNF]
    exact sat_x0
  · rw [← hred, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    exact unsat_x0_not_x0

end CSLibExtTest.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThreeSatDecPolyManyOneRedMinimumCutLinearArrangementPlanarMaxDegreeThree
