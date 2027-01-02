/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrimeAttributeNameSatDecPolyManyOneRedPrimeAttributeName
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT to PRIME ATTRIBUTE NAME decision tests

One polynomial-time reduction accepts a satisfiable two-clause formula and rejects contradictory
unit clauses and a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PrimeAttributeNameSatDecPolyManyOneRedPrimeAttributeName

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    primeAttributeNameDec (f (encodeCNF [[(2, true), (4, false)], [(4, true)]])) = true ∧
    primeAttributeNameDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    primeAttributeNameDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_primeAttributeName
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨2, true, by simp, rfl⟩
    · exact ⟨4, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    have unit (b : Bool) : a 2 = b := by
      obtain ⟨i, c, hc, hval⟩ := ha [(2, b)] (by cases b <;> simp)
      simp only [List.mem_singleton, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact hval
    exact Bool.noConfusion ((unit true).symm.trans (unit false))
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end PrimeAttributeNameSatDecPolyManyOneRedPrimeAttributeName
end CSLibExtTest.Complexity.NPComplete
