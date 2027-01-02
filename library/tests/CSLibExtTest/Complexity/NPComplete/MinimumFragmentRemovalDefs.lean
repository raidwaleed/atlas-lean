/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumFragmentRemovalDefs

/-!
# Tests for the MINIMUM FRAGMENT REMOVAL decision problem
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumFragmentRemoval

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval

example : ¬ConflictAt [2] [1] 0 := by simp [ConflictAt, List.getD]

example : minimumFragmentRemovalDec [] = false := rfl

-- A deletion budget cannot repair a malformed input.
example : minimumFragmentRemovalDec (bitEncode
    ((2, [[0]], 1) : MinimumErrorCorrectionInstance)) = false := by
  simp [minimumFragmentRemovalDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection.WellFormed]

private def triangle (k : ℕ) : MinimumErrorCorrectionInstance :=
  (2, [[0, 0], [0, 1], [1, 2]], k)

example : ¬MinimumFragmentRemovalFeasible (triangle 0) := by
  rintro ⟨R, hR, ⟨c⟩⟩
  have h : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR)
  subst R
  let v (i : Fin 3) : ↥((↑(∅ : Finset (Fin 3)) : Set (Fin 3))ᶜ) := ⟨i, by simp⟩
  have h01 := c.valid (v := v 0) (w := v 1)
    ⟨by decide, .inl ⟨(1 : Fin 2), .inl ⟨rfl, rfl⟩⟩⟩
  have h02 := c.valid (v := v 0) (w := v 2)
    ⟨by decide, .inl ⟨(0 : Fin 2), .inl ⟨rfl, rfl⟩⟩⟩
  have h12 := c.valid (v := v 1) (w := v 2)
    ⟨by decide, .inl ⟨(0 : Fin 2), .inl ⟨rfl, rfl⟩⟩⟩
  omega

example : MinimumFragmentRemovalFeasible (triangle 1) := by
  refine ⟨{(2 : Fin 3)}, by decide, ⟨SimpleGraph.Coloring.mk (fun i => ⟨i.val.val, ?_⟩) ?_⟩⟩
  · have hi : i.val.val ≠ 2 := fun h => i.property (Finset.mem_singleton.mpr (Fin.ext h))
    have hlt : i.val.val < 3 := i.val.isLt
    omega
  · intro i j hij he
    exact hij.ne (Subtype.ext (Fin.ext (congrArg (@Fin.val 2) he)))

end CSLibExtTest.Complexity.NPComplete.MinimumFragmentRemoval
