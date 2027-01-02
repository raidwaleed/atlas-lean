/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolyTimeCore.Machines

/-!
# Tests for the explicit running times

The bounds as numbers, on inputs of a given encoded length.
-/

namespace CSLibExtTest.Computability.Complexity.PolyTimeCore.Machines

open Turing MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolyTimeCore

/-- On an encoded pair of length `5` the first projection takes at most `8` steps. -/
example : ∃ h : TM2ComputableInPolyTime (bitEncode (α := ℕ × Bool)) (bitEncode (α := ℕ)) Prod.fst,
    h.time.eval 5 = 8 := by
  obtain ⟨h, ht⟩ := exists_fst_time (α := ℕ) (β := Bool)
  exact ⟨h, by simp [ht]⟩

/-- Appending two lists of bits: at most `2 n + 4` steps for every encoded length `n`. -/
example (n : ℕ) : ∃ h : TM2ComputableInPolyTime (bitEncode (α := List Bool × List Bool))
    (bitEncode (α := List Bool)) (fun p => p.1 ++ p.2), h.time.eval n = 2 * n + 4 := by
  obtain ⟨h, ht⟩ := exists_append_time (α := Bool)
  exact ⟨h, by simp [ht]⟩

end CSLibExtTest.Computability.Complexity.PolyTimeCore.Machines
