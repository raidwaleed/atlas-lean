/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.CoordinateCoveringPairs

/-!
# Tests for coordinate-covering pairs

* On binary words of length one, the identity and the bit flip form a coordinate-covering pair.
* For that pair neither alternative holds for every ordered pair of words on its own, so the
  inclusive disjunction cannot be replaced by either alternative.
* For words of length one over the one-letter alphabet, with the identity for both maps, both
  alternatives hold at every ordered pair of words, and the two maps form a coordinate-covering
  pair: the alternatives are inclusive.
* On binary words of length one, two maps that both always return the word with letter `1` are
  not coordinate-covering.
* Words of length zero: no pair of maps is coordinate-covering.
* The empty alphabet with positive length: every pair of maps is coordinate-covering.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics

/-- The bit flip on binary words of length one. -/
private def bitFlip : (Fin 1 → Fin 2) → Fin 1 → Fin 2 := fun x i => x i + 1

private theorem eq_or_eq_add_one : ∀ a b : Fin 2, a = b ∨ b = a + 1 := by decide

-- The identity guesses `x` when the two words agree; the bit flip guesses `y` when they differ.
example : CoordinateCovering (H := 2) (s := 1) id bitFlip := by
  intro x y
  rcases eq_or_eq_add_one (x 0) (y 0) with h | h
  · exact Or.inl ⟨0, h⟩
  · exact Or.inr ⟨0, h⟩

-- The first alternative alone fails for this pair, at `x = 0`, `y = 1`.
example : ¬ ∀ x y : Fin 1 → Fin 2, ∃ i : Fin 1, x i = id y i := by
  intro h
  obtain ⟨i, hi⟩ := h (fun _ => 0) (fun _ => 1)
  rw [Subsingleton.elim i 0] at hi
  exact absurd hi (by decide)

-- The second alternative alone fails for this pair, at `x = y = 0`.
example : ¬ ∀ x y : Fin 1 → Fin 2, ∃ i : Fin 1, y i = bitFlip x i := by
  intro h
  obtain ⟨i, hi⟩ := h (fun _ => 0) (fun _ => 0)
  rw [Subsingleton.elim i 0] at hi
  exact absurd hi (by decide)

-- For words of length one over one letter, with the identity for both maps, both alternatives
-- hold at every pair, and the inclusive condition holds.
example (x y : Fin 1 → Fin 1) :
    (∃ i : Fin 1, x i = id y i) ∧ (∃ i : Fin 1, y i = id x i) :=
  ⟨⟨0, Subsingleton.elim _ _⟩, ⟨0, Subsingleton.elim _ _⟩⟩

example : CoordinateCovering (H := 1) (s := 1) id id :=
  fun _ _ => Or.inl ⟨0, Subsingleton.elim _ _⟩

-- Two maps that always return the all-ones word miss the pair `x = y = 0`.
example : ¬ CoordinateCovering (H := 2) (s := 1) (fun _ _ => 1) (fun _ _ => 1) := by
  intro h
  rcases h (fun _ => 0) (fun _ => 0) with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    · rw [Subsingleton.elim i 0] at hi
      exact absurd hi (by decide)

-- With no coordinates neither alternative can hold, even though the empty word exists.
example {H : ℕ} (f g : (Fin 0 → Fin H) → Fin 0 → Fin H) : ¬ CoordinateCovering f g := by
  intro h
  rcases h finZeroElim finZeroElim with ⟨i, _⟩ | ⟨i, _⟩ <;> exact i.elim0

-- With an empty alphabet and a positive length there are no words, so the condition is vacuous.
example {s : ℕ} (hs : 0 < s) (f g : (Fin s → Fin 0) → Fin s → Fin 0) :
    CoordinateCovering f g :=
  fun x => (x ⟨0, hs⟩).elim0

end MathlibExt.Combinatorics
