/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.TwoLevelParamagnetComplete

/-! # Tests for `Domains.Physics.TwoLevelParamagnetComplete` -/

open Asymptotics Filter Topology Real
open WantedExt.Physics

namespace DomainsTest.Physics.TwoLevelParamagnetComplete

/-- Nonzero positive test for `twoLevel_paramagnet_magnetization`: with `N = 2`, `μ₀ = 3`,
`k = 1`, `T = 6` (`μ₀ / (k * T) = 1 / 2`), at `B = 2 * log 2` we have `tanh (log 2) = 3 / 5`, so
`meanMoment (2 * log 2) = 9 / 5`, `M (2 * log 2) = 18 / 5`, `M (-2 * log 2) = -18 / 5`,
`M 0 < M (2 * log 2)`, `|M (2 * log 2)| < 6`, and the saturation and Curie-law conclusions hold. -/
example :
    let s : Fin 2 → ℝ := ![1, -1]
    let meanMoment : ℝ → ℝ := fun B =>
      ∑ i, Chemistry.FiniteEnsembles.boltzmannProb (fun j => -s j * 3 * B) (1 / (1 * 6)) i *
        (s i * 3)
    let M : ℝ → ℝ := fun B => 2 * meanMoment B
    meanMoment (2 * log 2) = 9 / 5 ∧
    M (2 * log 2) = 18 / 5 ∧
    M (-(2 * log 2)) = -(18 / 5) ∧
    M 0 < M (2 * log 2) ∧
    |M (2 * log 2)| < 6 ∧
    Tendsto M atTop (𝓝 6) ∧
    Tendsto M atBot (𝓝 (-6)) ∧
    (fun B : ℝ => M B - 2 * (3 : ℝ) ^ 2 / (1 * 6) * B) =O[𝓝 0] fun B : ℝ => B ^ 3 := by
  intro s meanMoment M
  have hmain := twoLevel_paramagnet_magnetization (N := 2) (μ₀ := 3) (k := 1) (T := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases hmain with ⟨hform, hodd, hmono, hbound, htop, hbot, hcurie⟩
  have htanh : tanh (3 * (2 * log 2) / (1 * 6)) = 3 / 5 := by
    have harg : (3 : ℝ) * (2 * log 2) / (1 * 6) = log 2 := by ring
    rw [harg, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg, exp_log (by norm_num)]
    norm_num
  have hmean_val : meanMoment (2 * log 2) = 9 / 5 := by
    have h1 : meanMoment (2 * log 2) = 3 * tanh (3 * (2 * log 2) / (1 * 6)) :=
      (hform (2 * log 2)).1
    rw [h1, htanh]
    norm_num
  have hM_val : M (2 * log 2) = 18 / 5 := by
    have h1 : M (2 * log 2) = 2 * 3 * tanh (3 * (2 * log 2) / (1 * 6)) :=
      (hform (2 * log 2)).2
    rw [h1, htanh]
    norm_num
  have h6 : (2 : ℝ) * 3 = 6 := by norm_num
  refine ⟨hmean_val, hM_val, ?_, ?_, ?_, ?_, ?_, hcurie⟩
  · have h1 : M (-(2 * log 2)) = -M (2 * log 2) := hodd (2 * log 2)
    rw [h1, hM_val]
  · exact hmono (by positivity)
  · rw [← h6]; exact hbound (2 * log 2)
  · rw [← h6]; exact htop
  · rw [← h6]; exact hbot

/-- Genuine negative boundary test (dropping `0 < T`): with `N = 1 > 0`, `μ₀ = 1 > 0`,
`k = 1 > 0`, and negative spin temperature `T = -1 < 0`, all other hypotheses hold, yet
`M B = -tanh B` fails `StrictMono M` (since `0 < 1` while `M 1 < M 0`). -/
example :
    let s : Fin 2 → ℝ := ![1, -1]
    let meanMoment : ℝ → ℝ := fun B =>
      ∑ i, Chemistry.FiniteEnsembles.boltzmannProb (fun j => -s j * 1 * B) (1 / (1 * (-1))) i *
        (s i * 1)
    let M : ℝ → ℝ := fun B => 1 * meanMoment B
    ¬ StrictMono M := by
  intro s meanMoment M hmono
  have h01 : M 0 < M 1 := hmono (by norm_num)
  have hM0 : M 0 = 0 := by
    simp only [M, meanMoment, Chemistry.FiniteEnsembles.boltzmannProb,
      Chemistry.FiniteEnsembles.partitionFunction, Fin.sum_univ_two, s,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hM1 : M 1 < 0 := by
    simp only [M, meanMoment, Chemistry.FiniteEnsembles.boltzmannProb,
      Chemistry.FiniteEnsembles.partitionFunction, Fin.sum_univ_two, s,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hZ : 0 < exp (-1) + exp 1 := by positivity
    have hlt : exp (-1) < exp 1 := exp_lt_exp.mpr (by norm_num)
    have hdiv : exp (-1) / (exp (-1) + exp 1) < exp 1 / (exp (-1) + exp 1) :=
      div_lt_div_of_pos_right hlt hZ
    have heq0 : -(1 / ((1 : ℝ) * -1)) * (-1 * 1 * 1) = -1 := by norm_num
    have heq1 : -(1 / ((1 : ℝ) * -1)) * (-(-1) * 1 * 1) = 1 := by norm_num
    rw [heq0, heq1]
    linarith
  linarith

end DomainsTest.Physics.TwoLevelParamagnetComplete
