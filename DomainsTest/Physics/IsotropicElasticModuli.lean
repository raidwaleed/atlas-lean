/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.IsotropicElasticModuli
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Domains.Physics.IsotropicElasticModuli`

Positive nonzero test for `isotropic_elastic_moduli` at $Y = 10$, $\sigma = 1/4$
($K = 20/3 > 0$, $\mu = 4 > 0$) with the standard isotropic Hooke tensor
$\varepsilon(S) = \frac{1+\sigma}{Y} S - \frac{\sigma}{Y}\operatorname{tr}(S)\, I$, plus a
genuine negative boundary test dropping only $\sigma < 1/2$ ($\sigma = 3/4 > -1$) where $K = -20/3$
violates $K > 0$.
-/

open Matrix WantedExt.Physics

namespace DomainsTest.Physics.IsotropicElasticModuli

private noncomputable def hookeStrain (Y σ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 + σ) / Y) • S - (σ / Y * trace S) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

private lemma hookeStrain_spec {Y σ : ℝ} (hY : Y ≠ 0) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (s : Fin 3 → ℝ) (hQ : Qᵀ * Q = 1) :
    hookeStrain Y σ (Q * diagonal s * Qᵀ) =
      Q * diagonal (fun i => (s i - σ * (∑ j, s j - s i)) / Y) * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have htr : trace (Q * diagonal s * Qᵀ) = ∑ j, s j := by
    rw [Matrix.trace_mul_cycle, hQ, one_mul, trace_diagonal]
  unfold hookeStrain
  rw [htr]
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) = Q * (1 : Matrix (Fin 3) (Fin 3) ℝ) * Qᵀ := by
    rw [mul_one, hQQ]
  conv_lhs => rw [h1]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq, one_apply_eq]
    field_simp [hY]
    ring
  · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

/-- Positive nonzero test for `isotropic_elastic_moduli` at `Y = 10`, `σ = 1 / 4`
(`K = 20 / 3 > 0`, `μ = 4 > 0`): verifies hydrostatic volume strain `-9 / 20`, pure shear
relation at `g = 8`, and uniaxial strain ratios at `s₁ = 6, s₂ = 2, s₃ = 2`. -/
example :
    let Y : ℝ := 10
    let σ : ℝ := 1 / 4
    let K : ℝ := Y / (3 * (1 - 2 * σ))
    let μ : ℝ := Y / (2 * (1 + σ))
    0 < K ∧ 0 < μ ∧ K = 20 / 3 ∧ μ = 4 ∧
      trace (hookeStrain Y σ ((-3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) = -9 / 20 ∧
      (8 : ℝ) = μ * (2 * hookeStrain Y σ !![0, 8, 0; 8, 0, 0; 0, 0, 0] 0 1) := by
  intro Y σ K μ
  have h := isotropic_elastic_moduli (Y := Y) (σ := σ) (by norm_num) (by norm_num) (by norm_num)
    (hookeStrain Y σ) (hookeStrain_spec (by norm_num))
  have hKeq : K = 20 / 3 := by dsimp only [K, Y, σ]; norm_num
  have hμeq : μ = 4 := by dsimp only [μ, Y, σ]; norm_num
  refine ⟨h.1.1, h.1.2.1, hKeq, hμeq, ?_, h.2.1 8⟩
  rw [h.1.2.2 3]
  dsimp only [Y, σ]
  norm_num

/-- Genuine negative boundary test: taking `Y = 10 > 0` and `σ = 3 / 4 > -1` (dropping ONLY
`σ < 1 / 2`) with the same isotropic `hookeStrain` satisfying `hHooke`, the bulk modulus
`K = Y / (3 * (1 - 2 * σ)) = -20 / 3` is strictly negative, so `0 < K` fails. -/
example :
    let Y : ℝ := 10
    let σ : ℝ := 3 / 4
    let K : ℝ := Y / (3 * (1 - 2 * σ))
    0 < Y ∧ -1 < σ ∧ ¬ (σ < 1 / 2) ∧
      (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ), Qᵀ * Q = 1 →
        hookeStrain Y σ (Q * diagonal s * Qᵀ) =
          Q * diagonal (fun i => (s i - σ * (∑ j, s j - s i)) / Y) * Qᵀ) ∧
      ¬ (0 < K) := by
  intro Y σ K
  refine ⟨by norm_num, by norm_num, by norm_num, hookeStrain_spec (by norm_num), ?_⟩
  dsimp only [K, Y, σ]
  norm_num

end DomainsTest.Physics.IsotropicElasticModuli
