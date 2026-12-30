/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KLSBoundsJambulapatiLeeVempala2022Bound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the polylogarithmic bound on the KLS constant

These examples derive consequences of
`MathlibExt.Probability.KLS.jambulapatiLeeVempala2022_bound`: a bound with an integer exponent, a
Poincaré inequality for every isotropic log-concave law, an isoperimetric inequality for sets of
measure one half, and the case of the standard Gaussian law.
-/

open MeasureTheory MathlibExt.Probability.KLS MathlibExt.Probability.ThinShell
open scoped ENNReal

namespace MathlibExtTest.Probability.KLSBoundsJambulapatiLeeVempala2022Bound

/-- The exponent of the theorem. -/
private noncomputable def α : ℝ := 1 + (1 + 7 * √2 + √(53 - 4 * √2)) / 8

private lemma α_le_four : α ≤ 4 := by
  have h1 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 (by norm_num)
  have h2 : √(53 - 4 * √2) ≤ 8 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    linarith [Real.sqrt_nonneg 2]
  unfold α
  linarith

/-- The theorem bounds the inverse Cheeger constant of every isotropic log-concave law. -/
private lemma inverseCheeger_bound : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
      inverseCheegerConstant μ ≤ ENNReal.ofReal (C * Real.log n ^ α) := by
  obtain ⟨C, hC, N, hN, h⟩ := jambulapatiLeeVempala2022_bound
  exact ⟨C, hC, N, hN, fun n hn μ hμ =>
    (inverseCheegerConstant_le_dimensional hμ).trans (h n hn)⟩

-- A bound with an integer exponent.
example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    dimensionalKlsConstant n ≤ ENNReal.ofReal (C * Real.log n ^ 4) := by
  obtain ⟨C, hC, N, hN, h⟩ := jambulapatiLeeVempala2022_bound
  refine ⟨C, hC, N, hN, fun n hn => (h n hn).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  calc Real.log n ^ α ≤ Real.log n ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog α_le_four
    _ = _ := by norm_cast

-- The Poincaré constants of isotropic log-concave laws grow at most polylogarithmically.
example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
      smoothPoincareConstant μ ≤ 4 * ENNReal.ofReal (C * Real.log n ^ α) ^ 2 := by
  obtain ⟨C, hC, N, hN, h⟩ := inverseCheeger_bound
  exact ⟨C, hC, N, hN, fun n hn μ hμ =>
    (poincare_cheeger_upper_bound hμ).trans (by gcongr; exact h n hn μ hμ)⟩

-- Sets of measure one half have a large boundary.
example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
      ∀ A, MeasurableSet A → μ A = 1 / 2 →
        (ENNReal.ofReal (C * Real.log n ^ α))⁻¹ ≤ outerMinkowskiBoundary μ A / (1 / 2) := by
  obtain ⟨C, hC, N, hN, h⟩ := inverseCheeger_bound
  refine ⟨C, hC, N, hN, fun n hn μ hμ A hA hA2 => ?_⟩
  have h1 : cheegerCoefficient μ ≤ outerMinkowskiBoundary μ A / min (μ A) (1 - μ A) :=
    sInf_le ⟨A, hA, by rw [hA2]; simp, by rw [hA2]; simp, rfl⟩
  have h2 : min (μ A) (1 - μ A) = 1 / 2 := by rw [hA2]; simp
  rw [h2] at h1
  exact (ENNReal.inv_le_iff_inv_le.1 (h n hn μ hμ)).trans h1

-- The standard Gaussian law is one of the laws covered by the theorem.
example : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    inverseCheegerConstant (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ENNReal.ofReal (C * Real.log n ^ α) := by
  obtain ⟨C, hC, N, hN, h⟩ := inverseCheeger_bound
  exact ⟨C, hC, N, hN, fun n hn => h n hn _ (stdGaussian_isotropic_variance n (by omega)).1⟩

end MathlibExtTest.Probability.KLSBoundsJambulapatiLeeVempala2022Bound
