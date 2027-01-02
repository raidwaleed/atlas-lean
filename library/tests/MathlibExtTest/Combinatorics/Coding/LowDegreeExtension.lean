/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.LowDegreeExtension
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for low-degree extensions

Over the field with five elements, with the grid `{0, 1}²`, so `m (|H| - 1) = 2 < 4`:

* the extension of the table `f(u) = u_1 u_2` takes the value `4` at the point `(2, 2)`, outside
  the grid;
* for every `τ`, its values at the points `u τ + (1, 1)`, `u ≠ 0`, sum to `-1`.
-/

open MathlibExt.Combinatorics.Coding Finset

namespace MathlibExtTest.Combinatorics.Coding.LowDegreeExtension

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev grid : Finset (ZMod 5) := {0, 1}

private abbrev table (u : Fin 2 → grid) : ZMod 5 := u 0 * u 1

-- The Lagrange formula of the theorem.
private abbrev extension (x : Fin 2 → ZMod 5) : ZMod 5 :=
  ∑ u : Fin 2 → grid, table u * ∏ i, ∏ b ∈ grid.erase (u i : ZMod 5),
    (x i - b) / ((u i : ZMod 5) - b)

example : extension (fun _ => 2) = 4 := by decide +kernel

example (τ : Fin 2 → ZMod 5) :
    ∑ u : (ZMod 5)ˣ, extension (fun i => (u : ZMod 5) * τ i + 1) = -1 := by
  have h := (lowDegreeExtension_individual_degree grid (by simp) table).2.2.2 (by decide)
    (fun _ => ⟨1, by simp⟩) τ
  exact h.trans (by simp [table])

end MathlibExtTest.Combinatorics.Coding.LowDegreeExtension
