/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.AsymmetricTspHardness
import CSLibExt.Complexity.NPComplete.AsymmetricTspNPComplete

/-! # Tests for the reduction to TRAVELING SALESPERSON (ASYMMETRIC) -/

namespace MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec asymmetricTspDec :=
  satDec_polyManyOneRed_asymmetricTsp

-- An instance with a symmetric matrix is kept.
example : restrict (3, [[0, 1, 2], [1, 0, 1], [2, 1, 0]], 4) =
    (3, [[0, 1, 2], [1, 0, 1], [2, 1, 0]], 4) := by decide

-- This well-formed asymmetric instance has the tour `0, 1` of length `3`. Its matrix is not
-- symmetric, and the map sends it to `(0, [], 0)`.
example : WellFormed (2, [[0, 1], [2, 0]], 3) := by
  unfold WellFormed
  decide

example : AsymmetricTspFeasible (2, [[0, 1], [2, 0]], 3) :=
  ⟨[0, 1], by decide, by decide, by decide, by decide⟩

example : restrict (2, [[0, 1], [2, 0]], 3) = (0, [], 0) := by decide

-- An instance whose rows are too short is kept, and it is malformed for both problems.
example : restrict (2, [[0], []], 3) = (2, [[0], []], 3) := by decide

example : ¬ WellFormed (2, [[0], []], 3) ∧ ¬ Tsp.WellFormed (2, [[0], []], 3) := by
  unfold WellFormed Tsp.WellFormed
  decide

-- The empty bitstring does not decode to an instance, so it is a no-instance.
example : asymmetricTspDec [] = false := by
  have h : BitstringEncoding.bitDecode (α := AsymmetricTspInstance) [] = none := by decide
  rw [asymmetricTspDec, h]

example : Cslib.Complexity.NPComplete asymmetricTspDec := asymmetricTsp_npComplete

end MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp
