/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FrechetEfficienciesComplete
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Tests for `Domains.Economics.FrechetEfficienciesComplete`

Includes:
- Positive nonzero instantiation of `frechetEfficiencies_fixedPoint_iff` at
  $\alpha = 1/2$, $m = 1$, $\zeta = 1$, where the unique positive fixed-point parameter is
  $\theta = \Gamma(1/2)^2 = \pi$, plus a non-solution check at $\theta = 1 \neq \pi$.
- Genuine negative boundary test at $\theta = 0$ (violating only $0 < \theta$):
  the degenerate distribution $F(q) = 1$ ($q > 0$) still solves the fixed-point equation,
  so the `↔` characterization fails without $0 < \theta$.
-/

@[expose] public section

namespace DomainsTest.Economics.FrechetEfficienciesComplete

open WantedExt.Economics.FrechetEfficienciesWanted

private lemma gamma_half_sq_eq_pi :
    (1 * Real.Gamma (1 - (1 / 2 : ℝ))) ^ ((1 - (1 / 2 : ℝ))⁻¹) = Real.pi := by
  have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hinv : ((1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
  rw [hhalf, hinv, one_mul, Real.Gamma_one_half_eq]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt Real.pi_pos.le]

/-- Positive nonzero test: at $\alpha = 1/2$, $m = 1$, $\zeta = 1$, $\theta = \pi$ solves the
Fréchet fixed-point equation. -/
theorem frechetEfficiencies_fixedPoint_pi :
    SolvesFixedPoint (1 / 2) 1 1 (frechetCDF Real.pi 1) := by
  have hiff := frechetEfficiencies_fixedPoint_iff (1 / 2) 1 1 Real.pi
    (by norm_num) (by norm_num) one_pos one_pos Real.pi_pos
  exact hiff.mpr gamma_half_sq_eq_pi.symm

/-- Positive converse test: at $\alpha = 1/2$, $m = 1$, $\zeta = 1$, $\theta = 1 \neq \pi$ does
not solve the Fréchet fixed-point equation. -/
theorem frechetEfficiencies_fixedPoint_one_false :
    ¬ SolvesFixedPoint (1 / 2) 1 1 (frechetCDF 1 1) := by
  have hiff := frechetEfficiencies_fixedPoint_iff (1 / 2) 1 1 1
    (by norm_num) (by norm_num) one_pos one_pos one_pos
  rw [hiff, gamma_half_sq_eq_pi]
  have hpi : (1 : ℝ) < Real.pi := lt_of_lt_of_le (by norm_num) Real.two_le_pi
  exact hpi.ne

/-- Genuine negative boundary test: when $\theta = 0$ (all other hypotheses
$0 < \alpha < 1$, $0 < m$, $0 < \zeta$ hold), `frechetCDF 0 1` still satisfies
`SolvesFixedPoint (1 / 2) 1 1`, while $0 \neq (1 \cdot \Gamma(1 - 1/2))^{(1 - 1/2)^{-1}} = \pi$,
so the equivalence in `frechetEfficiencies_fixedPoint_iff` fails without $0 < \theta$. -/
theorem frechetEfficiencies_fixedPoint_theta_zero_counterexample :
    ¬ (SolvesFixedPoint (1 / 2) 1 1 (frechetCDF 0 1) ↔
        (0 : ℝ) = (1 * Real.Gamma (1 - (1 / 2 : ℝ))) ^ ((1 - (1 / 2 : ℝ))⁻¹)) := by
  intro hiff
  have hfp : SolvesFixedPoint (1 / 2) 1 1 (frechetCDF 0 1) := by
    intro q hq
    have hzero : ∫ z in Set.Ioi (0 : ℝ),
        (1 - frechetCDF 0 1 ((q / z) ^ (1 / (1 / 2 : ℝ)))) ∂(upstreamIntensity 1 1) = 0 := by
      have hcongr : ∀ z ∈ Set.Ioi (0 : ℝ),
          1 - frechetCDF 0 1 ((q / z) ^ (1 / (1 / 2 : ℝ))) = 0 := by
        intro z hz
        have hpos : 0 < (q / z) ^ (1 / (1 / 2 : ℝ)) :=
          Real.rpow_pos_of_pos (div_pos hq hz) _
        simp only [frechetCDF, hpos, ↓reduceIte, neg_zero, zero_mul, Real.exp_zero, sub_self]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
      simp
    rw [hzero]
    simp [frechetCDF, hq]
  have heq : (0 : ℝ) = Real.pi := by
    rw [← gamma_half_sq_eq_pi]
    exact hiff.mp hfp
  exact Real.pi_pos.ne heq

end DomainsTest.Economics.FrechetEfficienciesComplete
