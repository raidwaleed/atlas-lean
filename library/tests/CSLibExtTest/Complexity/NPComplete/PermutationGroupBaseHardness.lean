/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PermutationGroupBaseHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! Boundary cases and hardness transfer for the reduction to PERMUTATION GROUP BASE. -/

open Cslib.CookLevin Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.PermutationGroupBase

-- One map must distinguish a conjunction with no clauses from one with an empty clause.
-- The empty string is not the encoding of the empty conjunction: it has no clause count.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    permutationGroupBaseDec (f (encodeCNF [])) = true ∧
    permutationGroupBaseDec (f (encodeCNF [[]])) = false ∧
    permutationGroupBaseDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_permutationGroupBase
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

example : NPHard permutationGroupBaseDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_permutationGroupBase
