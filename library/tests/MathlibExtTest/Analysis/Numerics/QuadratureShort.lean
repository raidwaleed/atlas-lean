/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerics.QuadratureShort
import MathlibExt.Analysis.Numerical.MidpointRule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MathlibExt Polynomial Set

-- A signed rule exact on constants, with both endpoints as nodes.
example (a h M : ℝ) (g : ℝ → ℝ) (hh : 0 < h) (hg : ContDiffOn ℝ 1 g (Icc a (a + h)))
    (hM : ∀ t ∈ Icc a (a + h), |iteratedDerivWithin 1 g (Icc a (a + h)) t| ≤ M) :
    |(∫ t in a..a + h, g t) - h * (2 * g a - g (a + h))| ≤ M * h ^ 2 * 4 := by
  have he (P : ℝ[X]) (hd : P.natDegree ≤ 1 - 1) :
      (∫ t in (0 : ℝ)..1, P.eval t) = ∑ i : Fin 2, ![2, -1] i * P.eval (![0, 1] i) := by
    rw [eq_C_of_natDegree_le_zero hd]
    simp [Fin.sum_univ_two, intervalIntegral.integral_const]
    ring
  have hb := quadrature_short_interval_taylor_bound 1 ![2, -1] ![0, 1] le_rfl
    (by intro i; fin_cases i <;> norm_num) he a h M g hh hg hM
  norm_num [Fin.sum_univ_two, sub_eq_add_neg] at hb ⊢
  exact hb

-- For a rule exact on affine polynomials the factorial cancels the weight factor.
example (a h M : ℝ) (g : ℝ → ℝ) (hh : 0 < h) (hg : ContDiffOn ℝ 2 g (Icc a (a + h)))
    (hM : ∀ t ∈ Icc a (a + h), |iteratedDerivWithin 2 g (Icc a (a + h)) t| ≤ M) :
    |(∫ t in a..a + h, g t) - h * g (a + 1 / 2 * h)| ≤ M * h ^ 3 := by
  have he (P : ℝ[X]) (hd : P.natDegree ≤ 2 - 1) :
      (∫ t in (0 : ℝ)..1, P.eval t) = ∑ _ : Unit, 1 * P.eval (1 / 2) := by
    have hx := MetaMathlibExt.QuadratureRule.midpoint_exactUpTo_one zero_lt_one P hd
    rw [MetaMathlibExt.QuadratureRule.midpoint_eval,
      MetaMathlibExt.QuadratureWeight.weightedIntegral_eq_setIntegral _ _ (fun _ => 1)
        (fun _ => rfl)] at hx
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simpa using hx.symm
  have hb := quadrature_short_interval_taylor_bound 2 (fun _ : Unit => 1) (fun _ => 1 / 2)
    (by decide) (by intro i; norm_num) he a h M g hh hg hM
  norm_num [Nat.factorial] at hb ⊢
  exact hb
