/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ProjectionTrace

/-!
# Tests for pure-state projection probabilities
-/

open Matrix ProjectionTrace
open scoped ComplexConjugate

/-- In a family of orthogonal effects, each outcome has the stated trace and squared norm. -/
example {ι A : Type*} [Fintype ι] (u : {v : ι → ℂ // mass v = 1})
    (E : A → Matrix ι ι ℂ) (hs : ∀ a, (E a)ᴴ = E a) (hi : ∀ a, E a * E a = E a) :
    ∀ a, trace (E a * pureState u.val) = (fun i ↦ conj (u.val i)) ⬝ᵥ (E a *ᵥ u.val) ∧
      trace (E a * pureState u.val) = (↑(∑ i, ‖(E a *ᵥ u.val) i‖ ^ 2) : ℂ) :=
  fun a ↦ trace_pureState_of_unit u.val u.property (E a) (hs a) (hi a)

/-- The projection onto the occupied coordinate has probability one even with phase `I`. -/
example : trace (single true true 1 * pureState (Pi.single true Complex.I)) = 1 := by
  rw [(mass_eq_trace_of_orthogonal_effect _ (single true true 1)
    (by simp) (by rw [single_mul_single_same, one_mul])).2]
  simp [mass]
