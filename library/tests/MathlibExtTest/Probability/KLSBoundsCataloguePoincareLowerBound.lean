/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KLSBoundsCataloguePoincareLowerBound
import MathlibExt.Probability.Geometry.UniformInterval
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for the lower Poincaré–Cheeger comparison with coefficient `1/π`

The comparison is evaluated on the standard Gaussian law in every positive dimension and on the
isotropic uniform law on `[-√3, √3]`, and three corollaries are derived from it.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.ThinShell MathlibExt.Probability.KLS

namespace MathlibExtTest.Probability.KLSBoundsCataloguePoincareLowerBound

-- The standard Gaussian law has inverse Cheeger constant `√(π/2)`, so its smooth Poincaré
-- constant is at least `1/2`, in every positive dimension.
example {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (1 / 2) ≤
      smoothPoincareConstant (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h := catalogue_poincare_lower_bound hn (stdGaussian_isotropic_variance n hn).1
  rw [stdGaussian_inverseCheeger n hn, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h
  rwa [show 1 / Real.pi * (Real.pi / 2) = 1 / 2 by field_simp] at h

-- On the isotropic uniform law on `[-√3, √3]` the two comparisons bracket the smooth Poincaré
-- constant between multiples of the squared inverse Cheeger constant.
example :
    ENNReal.ofReal (1 / Real.pi) * inverseCheegerConstant (uniformInterval (√3)) ^ 2 ≤
        smoothPoincareConstant (uniformInterval (√3)) ∧
      smoothPoincareConstant (uniformInterval (√3)) ≤
        4 * inverseCheegerConstant (uniformInterval (√3)) ^ 2 :=
  ⟨catalogue_poincare_lower_bound one_pos uniformInterval_sqrt_three_isIsotropicLogConcave,
    poincare_cheeger_upper_bound uniformInterval_sqrt_three_isIsotropicLogConcave⟩

-- Solved for the inverse Cheeger constant: `ψ(μ)² ≤ π C_P(μ)`.
private theorem inverseCheeger_sq_le {n : ℕ} (hn : 0 < n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsIsotropicLogConcave μ) :
    inverseCheegerConstant μ ^ 2 ≤ ENNReal.ofReal Real.pi * smoothPoincareConstant μ := by
  have h := mul_le_mul_right (catalogue_poincare_lower_bound hn hμ) (ENNReal.ofReal Real.pi)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le, mul_one_div_cancel Real.pi_ne_zero,
    ENNReal.ofReal_one, one_mul] at h

-- A finite smooth Poincaré constant forces a finite inverse Cheeger constant.
example {n : ℕ} (hn : 0 < n) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsIsotropicLogConcave μ) (h : smoothPoincareConstant μ < ⊤) :
    inverseCheegerConstant μ < ⊤ := by
  by_contra! htop
  have h1 := inverseCheeger_sq_le hn hμ
  rw [top_le_iff.mp htop, ENNReal.top_pow two_ne_zero, top_le_iff] at h1
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h).ne h1

-- The coefficient `1/π` implies the comparison with the weaker coefficient `1/9`.
example {n : ℕ} (hn : 0 < n) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsIsotropicLogConcave μ) :
    ENNReal.ofReal (1 / 9) * inverseCheegerConstant μ ^ 2 ≤ smoothPoincareConstant μ := by
  refine le_trans ?_ (catalogue_poincare_lower_bound hn hμ)
  gcongr
  linarith [Real.pi_lt_four]

end MathlibExtTest.Probability.KLSBoundsCataloguePoincareLowerBound
