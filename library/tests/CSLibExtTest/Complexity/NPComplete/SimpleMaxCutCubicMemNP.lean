/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicMemNP

/-!
# Tests for the cubic SIMPLE MAX CUT verifier

Separate the vertices `0, 1` of `K₄` from `2, 3`, which cuts four edges. The certificate
deliberately lists vertex `1` twice.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutCubicMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance)
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic

private def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
private def inst : MaxCutInstance := (4, edges, 4)
private def witness : List ℕ := [1, 0, 1]

private theorem accepts : check inst witness = true := by decide

-- Three crossing edges are too few, and a certificate lists only vertices.
example : check inst [0] = false := by decide
example : check inst [0, 1, 4] = false := by decide

-- An isolated fifth vertex, a vertex count far beyond the number of edge ends, a vertex of degree
-- four, a zero bound, a repeated edge and a reversed edge are rejected.
example : check (5, edges, 4) witness = false := by decide
example : check (1000000000, edges, 4) witness = false := by decide
example : neighbors ((0, 4) :: edges) 14 0 = [1, 2, 3, 4] := by decide
example : check (5, (0, 4) :: edges, 4) witness = false := by decide
example : check (4, edges, 0) witness = false := by decide
example : check (4, (0, 1) :: edges, 4) witness = false := by decide
example : check (4, (1, 0) :: edges, 4) witness = false := by decide

-- The public theorem provides bounded witnesses and rejects malformed inputs.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval (bitEncode inst).length ∧ V (bitEncode inst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → V ([true], w) = false) := by
  obtain ⟨p, V, hV, h⟩ := simpleMaxCutCubic_mem_NP
  refine ⟨p, V, hV, (h _).mp ?_, fun w hw => ?_⟩
  · simpa only [simpleMaxCutCubicDec, bitDecode_bitEncode, decide_eq_true_eq] using
      check_sound accepts
  · have hd : bitDecode (α := MaxCutInstance) [true] = none := rfl
    by_contra! hv
    have ha := (h [true]).mpr ⟨w, hw, by simpa using hv⟩
    simp [simpleMaxCutCubicDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutCubicMemNP
