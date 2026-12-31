/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CompetitiveLocationMedianoid
import CSLibExt.Complexity.NPComplete.CompetitiveLocationMedianoidMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # SAT reduces to DISCRETE (r|X_p)-MEDIANOID: preserved answers and NP-completeness -/

namespace CSLibExtTest.Complexity.NPComplete.CompetitiveLocationMedianoid

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.CompetitiveLocationMedianoid

-- One map sends the empty formula, which every assignment satisfies, to a yes-instance, and the
-- formula with one empty clause, which no assignment satisfies, to a no-instance; the empty bit
-- string, which encodes no formula, also goes to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    competitiveLocationMedianoidDec (f (encodeCNF [])) = true ∧
    competitiveLocationMedianoidDec (f (encodeCNF [[]])) = false ∧
    competitiveLocationMedianoidDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_competitiveLocationMedianoid
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    simp only [satDec, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
    exact ⟨[], rfl, fun _ => false, by simp⟩
  · rw [← h]
    simp only [satDec, ite_eq_right_iff, Bool.true_eq_false, imp_false]
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] (by simp)
  · rw [← h]
    simp only [satDec, ite_eq_right_iff, Bool.true_eq_false, imp_false]
    rintro ⟨φ, he, -⟩
    simp [encodeCNF] at he

-- DISCRETE (r|X_p)-MEDIANOID is NP-hard, and with its membership in NP, NP-complete.
example : NPHard competitiveLocationMedianoidDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_competitiveLocationMedianoid

example : NPComplete competitiveLocationMedianoidDec :=
  NPComplete.mk competitiveLocationMedianoid_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_competitiveLocationMedianoid)

end CSLibExtTest.Complexity.NPComplete.CompetitiveLocationMedianoid
