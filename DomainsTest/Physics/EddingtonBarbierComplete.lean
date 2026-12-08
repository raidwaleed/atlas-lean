/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.EddingtonBarbierComplete
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DomainsTest.Physics.EddingtonBarbierCompleteTest

open Filter MeasureTheory Set
open scoped Topology
open WantedExt.Physics

/-- Positive test: affine gray-atmosphere source `S t = 2 + 3 * t`, direction `μ = 1 / 2`, and
exact solution `I t = 7 / 2 + 3 * t`. Verifies the emergent intensity `I 0 = 7 / 2 = S (1 / 2)`,
emergent flux `F = 4 * π = π * S (2 / 3)`, and limb-darkening quotient `(2 + 3 * ν) / 5`. -/
example :
    let S : ℝ → ℝ := fun t => 2 + 3 * t
    let I : ℝ → ℝ := fun t => 7 / 2 + 3 * t
    let I₀ : ℝ → ℝ := fun ν => ∫ t in Ici (0 : ℝ), S t * Real.exp (-t / ν) / ν
    I 0 = 7 / 2 ∧
      I 0 = I₀ (1 / 2) ∧
      2 * Real.pi * ∫ ν in (0 : ℝ)..1, I₀ ν * ν = 4 * Real.pi ∧
      I₀ (1 / 2) / I₀ 1 = 7 / 10 := by
  intro S I I₀
  have hS : ContinuousOn S (Ici 0) := by fun_prop
  have hGrowth : ∃ C : ℝ, ∀ t ∈ Ici (0 : ℝ), |S t| ≤ C * (1 + t) := by
    refine ⟨3, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := ht
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 + 3 * t)]
    linarith
  have hI : DifferentiableOn ℝ I (Ici 0) :=
    ((differentiable_id.const_mul (3 : ℝ)).const_add (7 / 2 : ℝ)).differentiableOn
  have hODE : ∀ t ∈ Ici (0 : ℝ), (1 / 2 : ℝ) * derivWithin I (Ici 0) t = I t - S t := by
    intro t ht
    have hd : HasDerivAt I 3 t := by
      have h1 : HasDerivAt (fun x : ℝ => (7 / 2 : ℝ) + 3 * x) (3 * 1) t :=
        ((hasDerivAt_id t).const_mul (3 : ℝ)).const_add (7 / 2 : ℝ)
      simpa only [mul_one] using h1
    have hdw : derivWithin I (Ici 0) t = 3 :=
      hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hdw]
    simp only [I, S]
    ring
  have hInfinity : Tendsto (fun t => Real.exp (-t / (1 / 2 : ℝ)) * I t) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t : ℝ => (7 / 2 + 3) * Real.exp (-t)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using hexp.const_mul (7 / 2 + 3 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (Real.exp_pos _).le (by simp only [I]; linarith)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h1 : Real.exp (-t / (1 / 2 : ℝ)) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2 : t * Real.exp (-t) ≤ 1 := by
        have hle : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        have := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-t)).le
        simpa [← Real.exp_add] using this
      have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [h1]
      simp only [I]
      nlinarith [Real.exp_pos (-t)]
  have hEB := eddington_barbier S I (1 / 2) (by norm_num) hS hGrowth hI hODE hInfinity
  have hLin := hEB.2.2 2 3 (fun _ _ => rfl)
  refine ⟨by norm_num [I], hEB.2.1, ?_, ?_⟩
  · have hF := hLin.2.2.2.1.1
    dsimp only at hF
    linarith
  · have hQ := hLin.2.2.2.2 (by norm_num) (1 / 2) (by norm_num)
    rw [hQ]
    norm_num

/-- Negative boundary test: dropping `hInfinity` (`exp (-t / μ) * I t → 0`) breaks the
emergent-intensity identity. With `S = 0`, `μ = 1`, and `I t = exp t`, the ODE `I' = I - 0`
holds everywhere on `Ici 0`, yet `I 0 = 1 ≠ 0 = ∫ t in Ici 0, S t * exp (-t / 1) / 1`. -/
example :
    let S : ℝ → ℝ := fun _ => 0
    let I : ℝ → ℝ := Real.exp
    ContinuousOn S (Ici 0) ∧
      (∃ C : ℝ, ∀ t ∈ Ici (0 : ℝ), |S t| ≤ C * (1 + t)) ∧
      DifferentiableOn ℝ I (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), (1 : ℝ) * derivWithin I (Ici 0) t = I t - S t) ∧
      I 0 ≠ ∫ t in Ici (0 : ℝ), S t * Real.exp (-t / 1) / 1 := by
  refine ⟨continuousOn_const, ⟨0, fun _ _ => by simp⟩,
    Real.differentiable_exp.differentiableOn, ?_, ?_⟩
  · intro t ht
    have hdw : derivWithin Real.exp (Ici 0) t = Real.exp t :=
      (Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hdw]
    simp
  · simp

end DomainsTest.Physics.EddingtonBarbierCompleteTest
