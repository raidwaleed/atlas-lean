/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GateMatrixLayout
import CSLibExt.Complexity.NPComplete.GateMatrixLayoutMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to GATE MATRIX LAYOUT
-/

namespace CSLibExtTest.Complexity.NPComplete.GateMatrixLayout

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GateMatrixLayout
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Hardness and membership use the same decision problem.
example : Cslib.Complexity.NPComplete gateMatrixLayoutDec :=
  Cslib.Complexity.NPComplete.mk gateMatrixLayout_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_gateMatrixLayout)

-- One polynomial-time map sends a formula with no clauses to a yes-instance, and sends a formula
-- with an empty clause and every string that encodes no formula to no-instances.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    gateMatrixLayoutDec (f (encodeCNF [])) = true ∧
    gateMatrixLayoutDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → gateMatrixLayoutDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_gateMatrixLayout
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    simp [CNFSat]

-- A formula is satisfiable exactly when its image decodes to a well-formed matrix with a layout.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧ ∀ φ : CNF, CNFSat φ ↔
    ∃ i : GateMatrixLayoutInstance, bitDecode (f (encodeCNF φ)) = some i ∧
      WellFormed i ∧ GateMatrixLayoutFeasible i := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_gateMatrixLayout
  refine ⟨f, hf, fun φ => ?_⟩
  rw [← satDec_encodeCNF, h]
  unfold gateMatrixLayoutDec
  cases bitDecode (α := GateMatrixLayoutInstance) (f (encodeCNF φ)) <;> simp

end CSLibExtTest.Complexity.NPComplete.GateMatrixLayout
