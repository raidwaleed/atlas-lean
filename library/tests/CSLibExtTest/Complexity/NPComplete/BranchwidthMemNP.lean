/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BranchwidthMemNP

/-! # Tests of branchwidth certificates and the encoded language -/

namespace CSLibExtTest.Complexity.NPComplete.BranchwidthMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Branchwidth

-- Two adjacent edges have a decomposition with one tree edge and one shared endpoint.
private def path : BranchwidthInstance := (3, [(0, 1), (1, 2)], 1)

private theorem path_accepted : branchwidthDec (bitEncode path) = true := by
  classical
  simp only [branchwidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  have h : Accept path ([(0, [1]), (1, [0])], [((0, 1), 0), ((1, 2), 1)],
      [([0], [1]), ([1], [1])]) := by
    simp [Accept, path, WellFormed, Valid, Rows, Labels, CutOK]
    rfl
  exact ⟨h.1, valid_sound h.1.1 (h.2.resolve_left (by decide))⟩

-- Row keys must agree with their positions.
example : ¬ Rows [(1, [0]), (0, [1])] := by unfold Rows; decide

-- The three neighbours of the centre need not be sorted, but must be distinct.
example : Rows [(0, [3, 1, 2]), (1, [0]), (2, [0]), (3, [0])] := by unfold Rows; decide
example : ¬ Rows [(0, [1, 1, 1]), (1, [0])] := by simp [Rows]

-- A single edge still needs both endpoints in range.
example : ¬ Accept (2, [(0, 2)], 0) ([], [], []) := by simp [Accept, WellFormed]

-- Omitting the shared endpoint fails even though the two sides separate the leaves.
example : ¬ CutOK [(0, [1]), (1, [0])] [((0, 1), 0), ((1, 2), 1)] 1 0 1 ([0], []) := by
  simp [CutOK]

example : branchwidthDec (bitEncode ((0, [], 0) : BranchwidthInstance)) = true := by
  classical
  simp [branchwidthDec, WellFormed, BranchwidthFeasible]

example : branchwidthDec (bitEncode ((2, [(1, 0)], 0) : BranchwidthInstance)) = true := by
  classical
  simp [branchwidthDec, WellFormed, BranchwidthFeasible]

example : branchwidthDec (bitEncode ((2, [(0, 1), (1, 0)], 2) : BranchwidthInstance)) = false := by
  classical
  simp [branchwidthDec, WellFormed]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ R (bitEncode path, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := branchwidth_mem_NP
  refine ⟨p, R, hR, (h _).mp path_accepted, fun w hw => ?_⟩
  have hbad : bitDecode (α := BranchwidthInstance) [true] = none := rfl
  by_contra! hn
  have ha := (h [true]).mpr ⟨w, hw, by simpa using hn⟩
  simp [branchwidthDec, hbad] at ha

end CSLibExtTest.Complexity.NPComplete.BranchwidthMemNP
