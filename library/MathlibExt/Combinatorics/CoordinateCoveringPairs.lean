/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic

/-!
# Coordinate-covering pairs

Words of length `s` over the alphabet `{0, …, H - 1}` are modelled as functions
`Fin s → Fin H`. This file defines when two maps on these words form a coordinate-covering
pair: for every ordered pair of words, the first map guesses a coordinate of the first word
from the second word, or the second map guesses a coordinate of the second word from the first.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Combinatorics

/-- **Coordinate-covering pairs.** For natural numbers `H` and `s`, let `X = [H]^s` be the words
of length `s` over the alphabet `[H] = {0, …, H - 1}`, modelled as functions `Fin s → Fin H`.
Two maps `f g : X → X` are coordinate-covering if, for every ordered pair of words `x, y ∈ X`,
some coordinate `i ∈ [s] = {0, …, s - 1}` satisfies `x i = f y i`, or some coordinate `i`
satisfies `y i = g x i`. The two alternatives are inclusive. The map `f` guesses a coordinate
of `x` from `y` alone, and `g` guesses a coordinate of `y` from `x` alone.

No condition is placed on `H` or `s`. For `s = 0` the only word is the empty word and there is
no coordinate, so no pair of maps is coordinate-covering; for `H = 0 < s` there are no words,
so every pair of maps is.

Source: OpenAI's unrefereed `ten-proofs` formal development, revision `94bc0feb`
(not read; unverified). -/
def CoordinateCovering {H s : ℕ} (f g : (Fin s → Fin H) → Fin s → Fin H) : Prop :=
  ∀ x y : Fin s → Fin H, (∃ i : Fin s, x i = f y i) ∨ (∃ i : Fin s, y i = g x i)

end MathlibExt.Combinatorics
