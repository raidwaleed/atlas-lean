/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.UniformFamily
import Mathlib.Analysis.Complex.Basic

open UniformFamily

-- Taking uniform approximants twice gives no new functions, even without a topology on X.
example {X : Type*} (A : Set (X → ℝ)) (f : X → ℝ) (hf : approx {g | approx A g} f) :
    approx A f :=
  approx_transitive A _ f hf (fun _ hg => hg)

-- A nonempty list allows every coefficient to be zero.
example {X : Type*} (A : Set (X → ℂ)) (hA : A.IsFunctionAlgebra)
    (hb : ∀ g ∈ A, ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) (f : X → ℂ) (hf : approx A f) :
    approx A (fun _ => 0) := by
  simpa using approx_linear_combination A 1 hA hb one_pos (fun _ => 0) (fun _ => f) (fun _ => hf)

-- The empty family is a bounded function algebra, but it cannot approximate the empty sum.
example : (∅ : Set (Unit → ℝ)).IsFunctionAlgebra ∧
    (∀ g ∈ (∅ : Set (Unit → ℝ)), ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) ∧
    ¬approx ∅ (fun _ : Unit => ∑ _ : Fin 0, (0 : ℝ)) := by
  refine ⟨by simp [Set.IsFunctionAlgebra], by simp, fun h => ?_⟩
  obtain ⟨g, hg, _⟩ := h 1 one_pos
  exact hg

-- The zero algebra admits positive powers of zero, but not its zeroth power.
example : let A : Set (Unit → ℝ) := {0}
    (∀ n : ℕ, 1 ≤ n → approx A (fun _ => (0 : ℝ) ^ n)) ∧
      ¬approx A (fun _ => (0 : ℝ) ^ 0) := by
  intro A
  have hA : A.IsFunctionAlgebra := by simp [A, Set.IsFunctionAlgebra]
  have hb : ∀ g ∈ A, ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B := by
    rintro g (rfl : g = 0)
    exact ⟨0, by simp⟩
  have hz : approx A 0 := fun ε hε => ⟨0, rfl, fun _ => by simpa using hε⟩
  refine ⟨approx_positive_power A 0 hA hb hz, fun h => ?_⟩
  obtain ⟨g, hg, he⟩ := h 1 one_pos
  have hg' : g = 0 := hg
  simpa [hg'] using he ()
