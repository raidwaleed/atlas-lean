/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThinShellBoundsThinShellVarianceConstantLtTop

/-!
# Tests for the finiteness of the thin-shell variance constant
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.ThinShell
open scoped ENNReal

namespace MathlibExtTest.Probability.ThinShellBoundsThinShellVarianceConstantLtTop

/-- One real constant bounds the normalized radius variance in every positive dimension. -/
example : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ μ : Measure (EuclideanSpace ℝ (Fin n)),
    IsIsotropicLogConcave μ → normalizedRadiusVariance μ ≤ ENNReal.ofReal C :=
  ⟨thinShellVarianceConstant.toReal, fun _ hn _ hμ => by
    rw [ENNReal.ofReal_toReal thinShellVarianceConstant_lt_top.ne]
    exact normalizedRadiusVariance_le_constant hn hμ⟩

/-- The thin-shell widths of all positive dimensions are bounded by one real constant. -/
example : ∃ C : ℝ, ∀ n : ℕ, 0 < n → thinShellWidth n ≤ ENNReal.ofReal C := by
  have h : ENNReal.rpow thinShellVarianceConstant (1 / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) thinShellVarianceConstant_lt_top.ne
  refine ⟨(ENNReal.rpow thinShellVarianceConstant (1 / 2)).toReal, fun n hn => ?_⟩
  rw [ENNReal.ofReal_toReal h]
  exact thinShellWidth_le_sqrt_constant hn

/-- As a real number, the constant is at least the value `2` attained by Gaussian laws. -/
example : 2 ≤ thinShellVarianceConstant.toReal := by
  simpa using ENNReal.toReal_mono thinShellVarianceConstant_lt_top.ne
    two_le_thinShellVarianceConstant

/-- The radius of a standard Gaussian vector in dimension three has finite mean square distance
to `√3`. -/
example : ∫⁻ x, ENNReal.ofReal ((‖x‖ - √((3 : ℕ) : ℝ)) ^ 2)
    ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) < ⊤ :=
  (radius_fluctuation_le_constant (by norm_num)
    (stdGaussian_isotropic_variance 3 (by norm_num)).1).trans_lt thinShellVarianceConstant_lt_top

end MathlibExtTest.Probability.ThinShellBoundsThinShellVarianceConstantLtTop
