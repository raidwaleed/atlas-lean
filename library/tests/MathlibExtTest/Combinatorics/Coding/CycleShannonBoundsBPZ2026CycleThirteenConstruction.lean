/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBPZ2026CycleThirteenConstruction

/-!
# Tests for the thirteen-cycle construction
-/

namespace MathlibExtTest.Combinatorics.Coding

open MathlibExt.Combinatorics.Coding.CycleGraphCode
open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

example : bpzC13Pi2.code = 3911029096 := by decide +kernel

-- The final code is strictly larger than the ordinary product of 72 one-block codes.
example : ∃ A : Finset (Fin 432 → ZMod 13), IsCycleCode 13 A ∧ 62530 ^ 72 < A.card := by
  obtain ⟨A, hA, hcard⟩ := bpz2026CycleThirteenConstruction
  refine ⟨A, hA, ?_⟩
  rw [hcard]
  decide +kernel

end MathlibExtTest.Combinatorics.Coding
