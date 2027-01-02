/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CyclicPayoff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Payoff tests at a pure strategy, a positive mixture, and a zero equalizer
-/

open Matrix Convexity CyclicPayoff

private noncomputable def exchange : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

-- A pure rest point in the two-strategy game.
example : ![1, 0] ⬝ᵥ (exchange *ᵥ ![1, 0]) ≤ 0 := by
  refine (boundary_payoff_nonpos_of_monocyclic exchange ![1, 0] le_rfl ?_ ?_ ?_ ?_ ?_ ?_
    ⟨1, rfl⟩).2
  · intro i; fin_cases i <;> rfl
  · intro j; fin_cases j <;> norm_num [exchange]
  · intro i j hij hnext
    exact False.elim ((by decide : ∀ a b : Fin 2, a ≠ b → a ≠ b + 1 → False) i j hij hnext)
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [exchange, mulVec, dotProduct, Fin.sum_univ_two]

-- The same game has a row with both weights and both column payoffs positive.
example : ∃ p : StdSimplex ℝ (Fin 2), (∀ i, 0 < p.weights i) ∧
    ∀ j, 0 < (p.weights ᵥ* exchange) j := by
  let z : Fin 2 → ℝ := fun _ => 1 / 2
  refine (mixed_payoff_of_interior_rest exchange z ?_ (fun _ => by norm_num [z]) ?_).1 ?_
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [exchange]
  · intro i; fin_cases i <;> norm_num [exchange, z, mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [exchange, z, mulVec, dotProduct, Fin.sum_univ_two]

-- The weak branch applies at equality without a strict sign hypothesis.
example {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (hA : CycleBound A) (hz : ∀ i, 0 < z i) (he : A *ᵥ z = 0) :
    ∃ p : StdSimplex ℝ (Fin n), ∀ j, (p.weights ᵥ* A) j ≤ 0 := by
  exact (mixed_payoff_of_interior_rest A z hA hz (by simp [he])).2 (by simp [he])
