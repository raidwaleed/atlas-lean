/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVotersHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Test the voter-deletion reduction on empty, contradictory, and malformed SAT inputs
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVoters

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    condorcetConstructiveControlByDeletingVotersDec (f (encodeCNF [])) = true ∧
    condorcetConstructiveControlByDeletingVotersDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    condorcetConstructiveControlByDeletingVotersDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_condorcetConstructiveControlByDeletingVoters
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)
