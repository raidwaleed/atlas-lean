/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonianHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for planar four-regular Hamiltonian feedback vertex set

The same reduction must preserve both truth values and reject a malformed SAT input.
The target rejects zero budget, even on a graph with no vertices to delete.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open FeedbackVertexSetPlanarFourRegularHamiltonian

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    feedbackVertexSetPlanarFourRegularHamiltonianDec (f (encodeCNF [])) = true ∧
    feedbackVertexSetPlanarFourRegularHamiltonianDec (f (encodeCNF [[]])) = false ∧
    feedbackVertexSetPlanarFourRegularHamiltonianDec (f []) = false := by
  obtain ⟨f, hf, eq⟩ := satDec_polyManyOneRed_feedbackVertexSetPlanarFourRegularHamiltonian
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← eq, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← eq, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← eq]
    exact satDec_of_decodeCNF_eq_none rfl

example (n : ℕ) (E : List (ℕ × ℕ)) :
    feedbackVertexSetPlanarFourRegularHamiltonianDec
      (bitEncode ((n, E, 0) : FeedbackVertexSet.FeedbackVertexSetInstance)) = false := by
  classical
  simp [feedbackVertexSetPlanarFourRegularHamiltonianDec, WellFormed,
    FeedbackVertexSetPlanar.WellFormed, bitDecode_bitEncode]
