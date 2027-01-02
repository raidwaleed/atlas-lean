/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixationTimeRecessive

/-! # Normalized recessive sweep limits along integer selection strengths -/

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep

example (ℱ : ℝ → Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
    (μ : ℝ → Measure ℝ) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (X : ℝ → ℝ≥0 → ℝ → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    let a (n : ℕ) := (n : ℝ) + 2
    (Tendsto (fun n => 2 * a n / log (a n) *
      ((∫ ω, (fixationTime (X (a n)) ω : ℝ) ∂μ (a n)) -
        4 * catalanConstant / √π * (1 / √(a n)))) atTop (𝓝 3)) ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto
        (fun n => a n * variance (fun ω => (fixationTime (X (a n)) ω : ℝ)) (μ (a n)))
        atTop (𝓝 c) := by
  dsimp only
  let a (n : ℕ) := (n : ℝ) + 2
  have ha : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hap (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hal (n : ℕ) : 0 < log (a n) := log_pos (by
    dsimp [a]
    linarith [show (0 : ℝ) ≤ n from n.cast_nonneg])
  obtain ⟨hm, c, hc, hv⟩ := fixationTime_recessive ℝ ℱ μ hμ X hX hX0
  constructor
  · have ht := (isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n => (div_pos (mul_pos (by norm_num) (hal n))
        (mul_pos (by norm_num) (hap n))).ne')).1 (hm.comp_tendsto ha)
    have hl := ht.const_mul (3 : ℝ)
    rw [mul_one] at hl
    refine hl.congr (fun n => ?_)
    simp only [Pi.div_apply, Function.comp_apply]
    let m := (∫ ω, (fixationTime (X (a n)) ω : ℝ) ∂μ (a n)) -
      4 * catalanConstant / √π * (1 / √(a n))
    change 3 * (m / (3 * log (a n) / (2 * a n))) = 2 * a n / log (a n) * m
    generalize m = v
    field_simp [(hap n).ne', (hal n).ne']
  · refine ⟨c, hc, ?_⟩
    have ht := (isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n => (div_pos hc (hap n)).ne')).1 (hv.comp_tendsto ha)
    have hl := ht.const_mul c
    rw [mul_one] at hl
    refine hl.congr (fun n => ?_)
    simp only [Pi.div_apply, Function.comp_apply]
    let v := variance (fun ω => (fixationTime (X (a n)) ω : ℝ)) (μ (a n))
    change c * (v / (c / a n)) = a n * v
    generalize v = w
    field_simp [hc.ne', (hap n).ne']

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
