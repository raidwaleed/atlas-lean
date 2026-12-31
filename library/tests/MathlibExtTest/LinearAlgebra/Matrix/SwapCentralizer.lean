/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SwapCentralizer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Tests for the affine centralizer of the coordinate swap
-/

open Matrix MathlibExt

/-- In characteristic two, the two off-axis coefficients may both be nonzero. -/
example :
    let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 1; 1, 0, 1; 1, 1, 1]
    let t : Fin 3 → ZMod 2 := ![1, 1, 0]
    let P : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
    M.det ≠ 0 ∧ M * P = P * M ∧ P *ᵥ t = t := by
  intro M t P
  exact (affine_commute_swap_iff M t).mpr ⟨0, 1, 1, 1, 1, 1, 0, rfl, rfl, by decide⟩

/-- No invertible commuting triple can have unequal first and second translations. -/
example {K : Type*} [Field K] (M : Matrix (Fin 3) (Fin 3) K) (t : Fin 3 → K)
    (ht : t 0 ≠ t 1) :
    let P : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
    ¬(M.det ≠ 0 ∧ M * P = P * M ∧ P *ᵥ t = t) := by
  intro P h
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := (affine_commute_swap_iff M t).mp h
  exact ht rfl

open MvPolynomial

/-- Translation by the same constant in all three coordinates commutes under substitution. -/
example {K : Type*} [Field K] (d : K) :
    let π : Fin 3 → MvPolynomial (Fin 3) K := ![X 1, X 0, X 2]
    let F := fun i : Fin 3 ↦ X i + C d
    ∀ i, aeval π (F i) = aeval F (π i) := by
  intro π F
  let M : Matrix (Fin 3) (Fin 3) K := 1
  have he : (fun i ↦ C (M i 0) * X 0 + C (M i 1) * X 1 + C (M i 2) * X 2 + C d) = F := by
    funext i
    fin_cases i <;> simp [M, F]
  have h := (affine_substitution_commute_swap_iff M (fun _ ↦ d)).mpr
    ⟨1, 0, 0, d, 0, 1, d, by rw [he]; funext i; fin_cases i <;> simp [F], by simp⟩
  rw [← he]
  exact h.2
