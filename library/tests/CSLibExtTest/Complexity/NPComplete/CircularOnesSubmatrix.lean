/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrix
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to circular ones submatrix -/

namespace CSLibExtTest.Complexity.NPComplete.CircularOnesSubmatrixReduction

open MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Hardness and membership use exactly the same decision problem.
private theorem complete : Cslib.Complexity.NPComplete circularOnesSubmatrixDec :=
  Cslib.Complexity.NPComplete.mk circularOnesSubmatrix_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_circularOnesSubmatrix)

-- Every NP problem reduces to circular ones submatrix through SAT.
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem) (hL : L ∈ Cslib.Complexity.NP) :
    Cslib.Complexity.PolyManyOneRed L circularOnesSubmatrixDec :=
  Cslib.Complexity.PolyManyOneRed.trans (MetaMathlibExt.cook_levin_SAT_np_complete.2 L hL)
    satDec_polyManyOneRed_circularOnesSubmatrix

-- One polynomial map must accept the empty conjunction, reject an empty clause, and reject
-- every input on which the SAT decoder fails.
private theorem boundary_cases : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    circularOnesSubmatrixDec (f (encodeCNF [])) = true ∧
    circularOnesSubmatrixDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → circularOnesSubmatrixDec (f x) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_circularOnesSubmatrix
  refine ⟨f, hf, ?_, ?_, fun x hx => (he x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]

end CSLibExtTest.Complexity.NPComplete.CircularOnesSubmatrixReduction
