/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarThreeSatNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for PLANAR 3SAT

Adapted from the tests in
`CSLibExtTest.Complexity.NPComplete.PlanarThreeSatVariableCycleNPComplete`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PlanarThreeSat

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PlanarThreeSat

-- Repeated occurrences share a variable, even across clauses of opposite signs.
private def clash : PlanarThreeSatInstance :=
  (3, [[(0, true), (0, true), (0, true)], [(0, false)]])

example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    ComplexityTheory.IsPolyTime R ∧
      ¬∃ w, w.length ≤ p.eval (bitEncode clash).length ∧ R (bitEncode clash, w) := by
  obtain ⟨p, R, hp, check⟩ := planarThreeSat_npComplete.1
  refine ⟨p, R, hp, fun h => ?_⟩
  have accepted := (check (bitEncode clash)).mpr h
  simp only [planarThreeSatDec, bitDecode_bitEncode, decide_eq_true_eq] at accepted
  obtain ⟨_, v, _, hv⟩ := accepted
  simp [clash, -Cslib.Logic.LegacyPL.CNFClause.satisfies_def] at hv

example : Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec planarThreeSatDec :=
  planarThreeSat_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.PlanarThreeSat
