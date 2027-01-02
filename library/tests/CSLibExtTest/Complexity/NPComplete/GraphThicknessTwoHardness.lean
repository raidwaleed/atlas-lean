/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphThicknessTwoHardness
import CSLibExt.Complexity.NPComplete.GraphThicknessTwoMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to GRAPH THICKNESS 2

A single polynomial-time map sends a satisfiable formula to a yes-instance, and an unsatisfiable
formula and a bit string that encodes no formula to no-instances. With the membership in NP, the
reduction makes GRAPH THICKNESS 2 NP-complete.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphThicknessTwoHardness

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    -- `(x₀ ∨ ¬x₁) ∧ x₁`
    graphThicknessTwoDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    -- `x₀ ∧ ¬x₀`
    graphThicknessTwoDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    -- no formula
    graphThicknessTwoDec (f [true, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_graphThicknessTwo
  have yes {x : List Bool} (hx : x ∈ SATLang) : graphThicknessTwoDec (f x) = true := by
    simp [← h, satDec, hx]
  have no {x : List Bool} (hx : x ∉ SATLang) : graphThicknessTwoDec (f x) = false := by
    simp [← h, satDec, hx]
  refine ⟨f, hf, yes ⟨_, rfl, fun _ => true, by simp⟩, no ?_, no ?_⟩
  · rintro ⟨φ, hφ, hs⟩
    simp [encodeCNF_injective hφ, CNFSat] at hs
  · rintro ⟨φ, hφ, -⟩
    simpa [show decodeCNF [true, true] = none from rfl] using congrArg decodeCNF hφ

example : Cslib.Complexity.NPComplete graphThicknessTwoDec :=
  .mk graphThicknessTwo_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_graphThicknessTwo)

end CSLibExtTest.Complexity.NPComplete.GraphThicknessTwoHardness
