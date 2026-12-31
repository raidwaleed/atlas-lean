/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CostParametricLinearProgrammingHardness
import CSLibExt.Complexity.NPComplete.CostParametricLinearProgrammingNPComplete

/-!
# Tests for cost-parametric linear programming

* A single polynomial-time many-one reduction from 3SAT sends the empty conjunction to a
  yes-instance, a satisfiable clause with four copies of a literal to a no-instance and the
  empty bit string to a no-instance.
* The second example checks NP-completeness of the encoded decision problem.
-/

open Cslib.CookLevin Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, sat3Dec x = costParametricLinearProgrammingDec (f x)) ∧
    costParametricLinearProgrammingDec (f (encodeCNF [])) = true ∧
    costParametricLinearProgrammingDec (f (encodeCNF [List.replicate 4 (0, true)])) = false ∧
    costParametricLinearProgrammingDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := sat3Dec_polyManyOneRed_costParametricLinearProgramming
  refine ⟨f, hf, h, ?_, ?_, ?_⟩ <;> rw [← h, sat3Dec]
  · rw [decide_eq_true_eq]
    exact ⟨[], rfl, rfl, fun _ => true, by simp⟩
  · rw [decide_eq_false_iff_not]
    rintro ⟨φ, he, h3, _⟩
    rw [encodeCNF_injective he] at h3
    contradiction
  · rw [decide_eq_false_iff_not]
    rintro ⟨φ, he, _⟩
    have hh := decodeCNF_encodeCNF φ
    rw [he] at hh
    contradiction

example : Cslib.Complexity.NPComplete costParametricLinearProgrammingDec :=
  costParametricLinearProgramming_npComplete
