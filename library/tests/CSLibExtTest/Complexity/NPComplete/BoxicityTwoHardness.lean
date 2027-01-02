/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoxicityTwoHardness
import CSLibExt.Complexity.NPComplete.BoxicityTwoMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to BOXICITY AT MOST 2

Tests included in this file:
- The doubled graph of one edge is the 4-cycle. An edge out of range, a repeated edge and a bit
  string that decodes to no bipartite graph give no-instances.
- One reduction accepts the empty formula and the satisfiable formula `x ∨ ¬y`, and rejects the
  empty clause, the formula `x ∧ ¬x` and the empty bit string, which encodes no formula.
- With membership in NP, the reduction makes BOXICITY AT MOST 2 NP-complete.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoxicityTwoHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete BoxicityTwo
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary

-- The copies of the two ends of the edge are `0`, `1` and `2`, `3`.
example : double (1, 1, [(0, 0)]) = (4, [(0, 2), (0, 3), (1, 2), (1, 3)]) := by decide

example : boxicityTwoDec (bitEncode ((4, [(0, 2), (0, 3), (1, 2), (1, 3)]) : BoxicityTwoInstance)) =
    true := by
  simp only [boxicityTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact (double_correct (1, 1, [(0, 0)])).mp ⟨by simp [GridIntersectionGraphRecognition.WellFormed],
    fun _ => (0, 0, 0), fun _ => (0, 0, 0), by simp, by simp, by simp [Fin.forall_fin_one],
    by simp [Fin.forall_fin_one], by simp⟩

-- An edge that is out of range becomes a loop.
example : double (1, 1, [(1, 0)]) = (4, [(0, 0)]) := by decide

example : boxicityTwoDec (bitEncode (double (1, 1, [(1, 0)]))) = false := by
  simp [boxicityTwoDec, wellFormed_double, GridIntersectionGraphRecognition.WellFormed]

-- The copies of a repeated edge are repeated.
example : boxicityTwoDec (bitEncode (double (1, 1, [(0, 0), (0, 0)]))) = false := by
  simp [boxicityTwoDec, wellFormed_double, GridIntersectionGraphRecognition.WellFormed]

-- A dangling continuation bit does not decode to a bipartite graph.
example : boxicityTwoDec (reduce [true]) = false := by
  rw [← reduce_correct]
  rfl

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    boxicityTwoDec (f (encodeCNF [])) = true ∧
    boxicityTwoDec (f (encodeCNF [[(0, true), (1, false)]])) = true ∧
    boxicityTwoDec (f (encodeCNF [[]])) = false ∧
    boxicityTwoDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    boxicityTwoDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_boxicityTwo
  refine ⟨f, hf, ?_⟩
  simp only [← h, ← Bool.not_eq_true, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ⟨fun _ => true, by simp⟩, ?_, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    simp at hv
  · rintro ⟨v, hv⟩
    simp at hv
  · simp [satDec_of_decodeCNF_eq_none (x := []) rfl]

example : NPComplete boxicityTwoDec :=
  .mk boxicityTwo_mem_NP
    (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_boxicityTwo)

end CSLibExtTest.Complexity.NPComplete.BoxicityTwoHardness
