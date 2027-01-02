/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.GottschalkSurjunctivity
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Defs

/-!
# Tests for the counterexample to Gottschalk's surjunctivity conjecture

The shift is evaluated on the cyclic group of order three. The implication in the conjecture is
proved for finite groups and for alphabets with at most one letter, so the counterexample has an
infinite group and an alphabet with two different letters.
-/

namespace MathlibExtTest.Algebra.GottschalkSurjunctivity

open MathlibExt.Algebra.GottschalkSurjunctivityWanted

/-- The shift by `1` moves the value at `0` to `1` in the cyclic group of order three. -/
example : shiftMap (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)
    (fun h => decide (h = Multiplicative.ofAdd 0)) =
      fun h => decide (h = Multiplicative.ofAdd 1) := by
  decide

/-- The shift is a left action. -/
example {G A : Type} [Group G] (g h : G) (x : G → A) :
    shiftMap G (g * h) x = shiftMap G g (shiftMap G h x) := by
  funext k
  simp [shiftMap, mul_assoc]

/-- For a finite group, every injective self-map of the configurations is surjective. -/
theorem surjective_of_finite {G A : Type} [Finite G] [Finite A] {φ : (G → A) → (G → A)}
    (h : Function.Injective φ) : Function.Surjective φ :=
  Finite.surjective_of_injective h

/-- The counterexample: an infinite group, a finite alphabet with two different letters, and a
continuous equivariant map which is injective and misses a configuration. -/
theorem exists_infinite_counterexample :
    ∃ (G : Type) (_ : Group G) (A : Type) (_ : Fintype A) (_ : TopologicalSpace A)
      (_ : DiscreteTopology A) (φ : (G → A) → (G → A)), Infinite G ∧ (∃ a b : A, a ≠ b) ∧
      Continuous φ ∧ (∀ g x, φ (shiftMap G g x) = shiftMap G g (φ x)) ∧ Function.Injective φ ∧
      ∃ y, ∀ x, φ x ≠ y := by
  by_contra hne
  refine conjecture_refuted ?_
  intro G _ A _ _ _ φ hc he hi
  by_contra hs
  refine hne ⟨G, inferInstance, A, inferInstance, inferInstance, inferInstance, φ, ?_, ?_, hc, he,
    hi, ?_⟩
  · refine not_finite_iff_infinite.1 fun hG => ?_
    exact hs (surjective_of_finite hi)
  · by_contra hA
    push Not at hA
    exact hs fun y => ⟨y, funext fun g => hA _ _⟩
  · simpa [Function.Surjective] using hs

/-- The conjecture fails although its instance for the cyclic group of order three and a two-letter
alphabet holds. -/
example : ¬ conjecture ∧ ∀ φ : (Multiplicative (ZMod 3) → Bool) → (Multiplicative (ZMod 3) → Bool),
    Function.Injective φ → Function.Surjective φ :=
  ⟨conjecture_refuted, fun _ h => surjective_of_finite h⟩

end MathlibExtTest.Algebra.GottschalkSurjunctivity
