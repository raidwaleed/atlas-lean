/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PrincipalMinorTuringComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.PrincipalMinorTuringCompleteTest

open Matrix
open WantedExt.Biology.PrincipalMinorTuringWanted

/-- Positive test: diagonal Hurwitz matrix `J = !![-2, 0; 0, -3]` satisfies all principal-minor
sign conditions, so `0 < (-1)^2 * (J - μ • diagonal ![1, 2]).det` and `0 ∉ spectrum ℂ _` for
`μ = 1`. -/
example :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 0; 0, -3]
    let d : Fin 2 → ℝ := ![1, 2]
    0 < (-1) ^ 2 * (J - (1 : ℝ) • diagonal d).det ∧
      (0 : ℂ) ∉ spectrum ℂ ((J - (1 : ℝ) • diagonal d).map (algebraMap ℝ ℂ)) := by
  intro J d
  have hJ : J.IsHurwitz := by
    intro z hz
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
    have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - J.map (algebraMap ℝ ℂ)).det =
        (z + 2) * (z + 3) := by
      simp [J, Matrix.det_fin_two, Matrix.algebraMap_matrix_apply]
    rw [hdet, mul_eq_zero] at hz
    rcases hz with h1 | h2
    · have : z = -2 := eq_neg_of_add_eq_zero_left h1
      simp [this]
    · have : z = -3 := eq_neg_of_add_eq_zero_left h2
      simp [this]
  have hminor : ∀ k : ℕ, 1 ≤ k → k ≤ 2 - 1 → ∀ w : Fin k → Fin 2, StrictMono w →
      0 ≤ (-1) ^ k * (J.submatrix w w).det := by
    intro k hk1 hk2 w _
    have hk : k = 1 := by omega
    subst hk
    have h0 : w 0 = 0 ∨ w 0 = 1 := by
      have hlt := (w 0).isLt
      omega
    rcases h0 with h | h <;> simp [J, h]
  have hres := neg_one_pow_mul_det_sub_smul_diagonal_pos J hJ hminor d
    (fun i => by fin_cases i <;> norm_num [d]) 1 zero_lt_one
  exact ⟨hres.1, hres.2.1⟩

/-- Negative boundary test: dropping `hminor` allows a Turing bifurcation! The classic 2-species
activator-inhibitor Jacobian `J = !![1, -2; 2, -3]` is Hurwitz (eigenvalue `-1` of multiplicity
`2`), yet fails `hminor` at `k = 1, w 0 = 0` (`(-1)^1 * J 0 0 = -1 < 0`). For `d = ![0, 1]` and
`μ = 1`, `det (J - μ D) = 0`, so `¬ (0 < (-1)^2 * (J - μ D).det)` and `0` is an eigenvalue. -/
example :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, -2; 2, -3]
    let d : Fin 2 → ℝ := ![0, 1]
    J.IsHurwitz ∧
      ¬ (0 < (-1) ^ 2 * (J - (1 : ℝ) • diagonal d).det) ∧
      (0 : ℂ) ∈ spectrum ℂ ((J - (1 : ℝ) • diagonal d).map (algebraMap ℝ ℂ)) := by
  intro J d
  have hJ : J.IsHurwitz := by
    intro z hz
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
    have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - J.map (algebraMap ℝ ℂ)).det =
        (z + 1) ^ 2 := by
      simp [J, Matrix.det_fin_two, Matrix.algebraMap_matrix_apply]
      ring
    rw [hdet, sq_eq_zero_iff] at hz
    have : z = -1 := eq_neg_of_add_eq_zero_left hz
    simp [this]
  have hdet0 : (J - (1 : ℝ) • diagonal d).det = 0 := by
    rw [one_smul, Matrix.det_fin_two]
    simp only [J, d, Fin.isValue]
    norm_num
  refine ⟨hJ, by rw [hdet0]; norm_num, ?_⟩
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  simp only [map_zero, zero_sub, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    hdet0, map_zero, mul_zero]

end DomainsTest.Biology.PrincipalMinorTuringCompleteTest
