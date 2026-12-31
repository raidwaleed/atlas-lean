/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BalancedBicliqueMemNP

/-! # Tests for the BALANCED BICLIQUE verifier -/

namespace CSLibExtTest.Complexity.NPComplete.BalancedBicliqueMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BalancedBiclique

/-- Both orientations occur, and the extra edge within the left side is allowed. -/
private abbrev square : BalancedBicliqueInstance :=
  (4, [(0, 2), (3, 0), (2, 1), (1, 3), (0, 1)], 2)

example : Accepts (square, [0, 1], [2, 3]) := by
  decide

/-- Repetition cannot substitute for a second vertex even when all cross edges exist. -/
example : ¬ Accepts (square, [0, 0], [2, 3]) := by
  decide

/-- Both diagonal pairs are present but a missing off-diagonal edge invalidates the sides. -/
example : ¬ Accepts ((4, [(0, 2), (1, 3)], 2), [0, 1], [2, 3]) := by
  decide

/-- Distinct raw spellings of `2` decode to the same vertex, so they still collide in the
distinctness check. -/
example : bitDecode (([[false], [false, true]].map delimit).flatten) = some [2, 2] ∧
    ¬ Accepts (square, [0, 1], [2, 2]) := by
  decide

/-- A truncated certificate does not decode. -/
example : bitDecode (α := List ℕ × List ℕ) [true] = none := rfl

/-- The public NP bound works even at zero vertices and side size zero. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w : List Bool,
        w.length ≤ p.eval (bitEncode ((0, [], 0) : BalancedBicliqueInstance)).length ∧
        R (bitEncode ((0, [], 0) : BalancedBicliqueInstance), w) = true := by
  obtain ⟨p, R, hp, h⟩ := balancedBiclique_mem_NP
  refine ⟨p, R, hp, (h _).mp ?_⟩
  simp only [balancedBicliqueDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, ∅, ∅, rfl, rfl, by simp, by simp⟩

end CSLibExtTest.Complexity.NPComplete.BalancedBicliqueMemNP
