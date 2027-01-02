/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinBisectionMemNP

/-!
# Tests for the MINIMUM BISECTION verifier

The exceptional edge list pays for a forced crossing. The partial sides need not enumerate
isolated vertices. Reversing the same edge does not give a valid second edge.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinBisectionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinBisection

example : check (2, [(0, 1)], 1) ([], [], [(0, 1)]) = true := by decide
example : check (2, [(0, 1)], 0) ([], [], [(0, 1)]) = false := by decide
example : check (2, [(0, 1)], 0) ([0, 1], [], []) = false := by decide
example : check (4, [(0, 1), (1, 0)], 0) ([0, 1], [], []) = false := by decide
example : check (4, [(0, 1), (1, 2)], 0) ([0, 1], [1, 2], []) = false := by decide
example : check (3, [], 0) ([], [], []) = false := by decide
example : check (0, [], 0) ([], [], []) = true := by decide
example : minBisectionDec [] = false := by rfl

-- The noncanonical payload `[false]` decodes to two.
example : (bitDecode (α := MinBisectionInstance)
    (delimit [false] ++ bitEncode (([(0, 1)], 1) : List (ℕ × ℕ) × ℕ))).any
      (fun i => check i ([0], [1], [(0, 1)])) = true := by decide

-- A constant-size certificate suffices even when almost all vertices are isolated.
example : minBisectionDec (bitEncode ((2 ^ 60, [(0, 1)], 0) : MinBisectionInstance)) = true := by
  classical
  simp only [minBisectionDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hw : WellFormed (2 ^ 60, [(0, 1)], 0) := by unfold WellFormed; decide
  exact ⟨hw, extend (A := [0, 1]) (B := []) (C := []) hw (by unfold Valid; decide)⟩

example : minBisectionDec ∈ Cslib.Complexity.NP := minBisection_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinBisectionMemNP
