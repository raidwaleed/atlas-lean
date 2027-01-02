/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantine
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to binary quadratic Diophantine equations
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine

-- A positive unit clause, two conflicting unit clauses, and all malformed SAT inputs.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    binaryQuadraticDiophantineDec (f (encodeCNF [[(0, true)]])) = true ∧
    binaryQuadraticDiophantineDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ w, decodeCNF w = none → binaryQuadraticDiophantineDec (f w) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_binaryQuadraticDiophantine
  refine ⟨f, hf, ?_, ?_, fun w hw => (h w).symm.trans (satDec_of_decodeCNF_eq_none hw)⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    obtain rfl := List.mem_singleton.mp hC
    exact ⟨0, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have hn : v 0 = false := by simpa using hv [(0, false)] (by simp)
    exact Bool.noConfusion (hp.symm.trans hn)

#print axioms satDec_polyManyOneRed_binaryQuadraticDiophantine
