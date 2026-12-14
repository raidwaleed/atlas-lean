/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse`

Positive nonzero test on a $2 \times 2$ covariance matrix (`B = !![1; 2]`, `W = !![1; -1]`,
`σ₁ = 1`, `σ₂ = 1`) verifying both `covariance_inv_eq` and the explicit nonzero inverse entry
`6 / 17`, plus a genuine negative boundary test dropping only `0 < σ₂`.
-/

namespace DomainsTest.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse

open scoped Matrix
open WantedExt.Biology.GroupwiseEQTLFastInverseWanted

example :
    let B : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => ![1, 2] i
    let W : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => ![1, -1] i
    let covariance : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 : ℝ) ^ 2 • 1 + (1 : ℝ) ^ 2 • (B * Bᵀ) + W * Wᵀ
    let T : Matrix (Fin 2) (Fin 2) ℝ :=
      ((1 : ℝ) ^ 2)⁻¹ •
        (1 - (1 : ℝ) ^ 2 •
          (B * ((1 : ℝ) ^ 2 • 1 + (1 : ℝ) ^ 2 • (Bᵀ * B))⁻¹ * Bᵀ))
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1 + Wᵀ * T * W
    covariance⁻¹ = T - T * W * S⁻¹ * Wᵀ * T ∧ covariance⁻¹ 0 0 = 6 / 17 := by
  intro B W covariance T S
  refine ⟨covariance_inv_eq 2 1 1 B W 1 1 one_pos, ?_⟩
  have hcov : covariance = !![(3 : ℝ), 1; 1, 6] := by
    ext i j
    simp only [covariance, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [B, W] <;> norm_num
  have hmul : covariance * !![(6 / 17 : ℝ), -1 / 17; -1 / 17, 3 / 17] = 1 := by
    rw [hcov]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  have hinv := Matrix.inv_eq_right_inv hmul
  rw [hinv]
  norm_num

/-- Genuine negative boundary test: dropping only `0 < σ₂` (setting `σ₂ = 0`, `σ₁ = 0`,
`B = 0`, `W = !![1]`) leaves `covariance = !![1]` (invertible) while `T = 0`, so the
Woodbury identity fails (`1 ≠ 0`). -/
example :
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covariance : Matrix (Fin 1) (Fin 1) ℝ :=
      (0 : ℝ) ^ 2 • 1 + (0 : ℝ) ^ 2 • (B * Bᵀ) + W * Wᵀ
    let T : Matrix (Fin 1) (Fin 1) ℝ :=
      ((0 : ℝ) ^ 2)⁻¹ •
        (1 - (0 : ℝ) ^ 2 •
          (B * ((0 : ℝ) ^ 2 • 1 + (0 : ℝ) ^ 2 • (Bᵀ * B))⁻¹ * Bᵀ))
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1 + Wᵀ * T * W
    covariance⁻¹ ≠ T - T * W * S⁻¹ * Wᵀ * T := by
  intro B W covariance T S h
  have hcov : covariance = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [covariance, W]
  have hT : T = 0 := by simp [T]
  rw [hcov, inv_one, hT] at h
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero] at h
  have h00 := congr_fun (congr_fun h 0) 0
  simp at h00

end DomainsTest.Biology.StatisticalGenetics.GroupwiseEQTLFastInverse
