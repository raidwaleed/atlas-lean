/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletionHardness

/-! # Tests for the no-wait job-shop reduction with release dates -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletion

open Cslib.CookLevin

-- The same polynomial-time map rejects a truncated input and a formula containing
-- an empty clause but accepts the empty conjunction.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec (f []) = false ∧
    twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec (f (encodeCNF [[]])) = false ∧
    twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec (f (encodeCNF [])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoMachineUnitNoWaitJobShopReleaseTotalCompletion
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h]
  have bad : [] ∉ SATLang := by
    rintro ⟨φ, he, -⟩
    have := decodeCNF_encodeCNF φ
    rw [he] at this
    contradiction
  have no : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] (by simp)
  have yes : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  simp only [satDec, ite_eq_right bad, ite_eq_right no, ite_eq_left yes, and_self]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletion
