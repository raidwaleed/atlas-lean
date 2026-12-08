/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.TaylorArisDispersionComplete
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-! # Tests for Taylor–Aris dispersion in a circular tube -/

namespace DomainsTest.Chemistry.TaylorArisDispersionComplete

open Set WantedExt.Chemistry

/-- Positive test: Poiseuille flow with `μ = 1`, `R = 2`, `D = 1`, `G = 4`, `z = 0` gives mean
velocity `U = 2`, polynomial mean `1 / 3`, and effective axial diffusivity `4 / 3 > 1`. -/
example :
    let mean : (ℝ → ℝ) → ℝ := fun f => (2 / (2 : ℝ) ^ 2) * ∫ r in (0 : ℝ)..2, r * f r
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity 4 1 2
      (FlowCoordinateBernoulli.crossSectionPoint 0 (r, 0)) 2
    mean (fun r => r ^ 2 * (1 - r ^ 2 / (2 : ℝ) ^ 2) ^ 2) = 1 / 3 ∧
      ∃ χ : ℝ → ℝ, (1 : ℝ) + mean (fun r => (u r - 2) * χ r) = 4 / 3 := by
  intro mean u
  have hU : FlowCoordinateBernoulli.pipeMeanVelocity 4 1 2 0 = 2 := by
    rw [FlowCoordinateBernoulli.pipeMeanVelocity_eq (by norm_num) (by norm_num) 4 0]
    norm_num
  have h := taylorAris_dispersion (μ := 1) (R := 2) (D := 1) 4 2 0
    (by norm_num) (by norm_num) (by norm_num) hU
  rcases h with ⟨_, ⟨χ, hχ⟩, hpoly, hall⟩
  rcases hall χ hχ with ⟨_, _, heff, _, _, _, _, _⟩
  refine ⟨hpoly.trans (by norm_num), χ, heff.trans (by norm_num)⟩

/-- Negative boundary test: dropping `0 < D` allows `D = -1` (with `μ = 1`, `R = 2`, `G = 4`,
`U = 2`, `z = 0`), where the explicit polynomial corrector gives `effective = -4 / 3 < -1 = D`,
refuting `D ≤ effective`. -/
example :
    let mean : (ℝ → ℝ) → ℝ := fun f => (2 / (2 : ℝ) ^ 2) * ∫ r in (0 : ℝ)..2, r * f r
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity 4 1 2
      (FlowCoordinateBernoulli.crossSectionPoint 0 (r, 0)) 2
    let χ : ℝ → ℝ := fun r => -((2 : ℝ) / (4 * (-1))) * (r ^ 2 - r ^ 4 / (2 * 2 ^ 2) - 2 ^ 2 / 3)
    FlowCoordinateBernoulli.pipeMeanVelocity 4 1 2 0 = 2 ∧
      ¬ ((-1 : ℝ) ≤ (-1 : ℝ) + mean (fun r => (u r - 2) * χ r)) := by
  intro mean u χ
  have hU : FlowCoordinateBernoulli.pipeMeanVelocity 4 1 2 0 = 2 := by
    rw [FlowCoordinateBernoulli.pipeMeanVelocity_eq (by norm_num) (by norm_num) 4 0]
    norm_num
  refine ⟨hU, ?_⟩
  have hu : ∀ r : ℝ, u r = 4 - r ^ 2 := by
    intro r
    simp only [u, FlowCoordinateBernoulli.pipePoiseuilleVelocity,
      FlowCoordinateBernoulli.crossSectionPoint, WithLp.ofLp_toLp, Matrix.cons_val_two,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero]
    ring
  let F : ℝ → ℝ := fun r => 5 * r ^ 4 / 12 - 5 * r ^ 6 / 48 + r ^ 8 / 128 - 2 * r ^ 2 / 3
  have hF : ∀ r ∈ uIcc (0 : ℝ) 2, HasDerivAt F (r * ((u r - 2) * χ r)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => 5 * x ^ 4 / 12) (5 * (4 * r ^ 3) / 12) r :=
      ((hasDerivAt_pow 4 r).const_mul 5).div_const 12
    have h2 : HasDerivAt (fun x : ℝ => 5 * x ^ 6 / 48) (5 * (6 * r ^ 5) / 48) r :=
      ((hasDerivAt_pow 6 r).const_mul 5).div_const 48
    have h3 : HasDerivAt (fun x : ℝ => x ^ 8 / 128) (8 * r ^ 7 / 128) r :=
      (hasDerivAt_pow 8 r).div_const 128
    have h4 : HasDerivAt (fun x : ℝ => 2 * x ^ 2 / 3) (2 * (2 * r ^ 1) / 3) r :=
      ((hasDerivAt_pow 2 r).const_mul 2).div_const 3
    convert ((h1.sub h2).add h3).sub h4 using 1
    rw [hu r]
    dsimp only [χ]
    ring
  have hint : ∫ r in (0 : ℝ)..2, r * ((u r - 2) * χ r) = F 2 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by
        have hEq : (fun r => r * ((u r - 2) * χ r)) =
            fun r => r * ((4 - r ^ 2 - 2) * χ r) := funext fun r => by rw [hu r]
        rw [hEq]
        dsimp only [χ]
        fun_prop) 0 2)
  simp only [mean, hint, F]
  norm_num

end DomainsTest.Chemistry.TaylorArisDispersionComplete
