/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.BlandAntiCycling
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tests for Bland's anti-cycling theorem

* Maximize `x 0` subject to `x 0 + x 1 = 1` and `0 ≤ x`, starting at the basis that consists of the
  column `1`. The objective is bounded by `1`, so the theorem gives an optimal solution.
* For the program with the constraint `x 0 = -1` and `0 ≤ x` in one variable, the only basis is not
  feasible, and no run from it ends at a feasible basis. So the hypothesis that the first basis is
  feasible cannot be dropped.
-/

open Matrix MathlibExt.Combinatorics.SimplexDictionaryWanted

namespace MathlibExt.Analysis.Convex.LPSimplex

/-- The basis that consists of the column `1`. -/
private def B₁ : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem submatrix_B₁ : (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ).submatrix id B₁ = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

example : ∃ x : Fin 2 → ℝ, (!![1, 1] *ᵥ x = ![1] ∧ 0 ≤ x) ∧
    IsMaxOn (fun x => ![1, 0] ⬝ᵥ x) {x : Fin 2 → ℝ | !![1, 1] *ᵥ x = ![1] ∧ 0 ≤ x} x := by
  have hu : IsUnit ((!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ).submatrix id B₁).det := by
    rw [submatrix_B₁, det_one]
    exact isUnit_one
  have hrank : (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ).rank = 1 := by
    refine le_antisymm (rank_le_height _) ?_
    have h := rank_mul_le_left (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)
    have h' : (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) * (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rwa [h', rank_one, Fintype.card_fin] at h
  obtain ⟨-, -, k, Bs, -, -, -, -, h | ⟨j, -, -, h⟩⟩ :=
    bland_anti_cycling (by norm_num) !![1, 1] ![1] ![1, 0] hrank B₁ hu (by
      rw [submatrix_B₁, inv_one, one_mulVec]
      intro i
      fin_cases i
      exact zero_le_one)
  · exact ⟨_, h.2.1, h.2.2⟩
  · refine absurd ⟨1, ?_⟩ h
    rintro _ ⟨x, ⟨hx, hx₀⟩, rfl⟩
    have h₁ : x 0 + x 1 = 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
    have h₂ : 0 ≤ x 1 := hx₀ 1
    simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, one_mul, zero_mul,
      add_zero]
    linarith

example (P : (Fin 1 ↪ Fin 1) → (Fin 1 ↪ Fin 1) → Prop) (B₀ : Fin 1 ↪ Fin 1) :
    ¬ ∃ (k : ℕ) (Bs : ℕ → Fin 1 ↪ Fin 1), Bs 0 = B₀ ∧ (∀ t < k, P (Bs t) (Bs (t + 1))) ∧
      IsFeasibleBasis (((1 : Matrix (Fin 1) (Fin 1) ℝ).submatrix id (Bs k))⁻¹ *ᵥ ![-1]) := by
  rintro ⟨k, Bs, -, -, h⟩
  have h₁ : (1 : Matrix (Fin 1) (Fin 1) ℝ).submatrix id (Bs k) = 1 := by
    ext i j
    rw [Subsingleton.elim j i, submatrix_apply, Subsingleton.elim (Bs k i) i, id]
  rw [h₁, inv_one, one_mulVec] at h
  have h₂ : (0 : ℝ) ≤ -1 := h 0
  norm_num at h₂

end MathlibExt.Analysis.Convex.LPSimplex
