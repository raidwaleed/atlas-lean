/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.Psychometric
import Mathlib.Tactic.Linarith

/-!
# Uniform-noise discrimination and power-function transducers
-/

open Domains.Biology.Neuroscience.Psychometric MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

-- The unit-width uniform law has flat tails. Its three-quarter threshold is one quarter.
example :
    let ρ := (Icc (-(1 / 2) : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ≥0∞)
    let μ := volume.withDensity ρ
    μ.real {w | 0 < (0 : ℝ) + w} = 1 / 2 ∧
    μ.real {w | 0 < 1 / 4 + w} = 3 / 4 ∧
    Tendsto (fun t : ℝ => cdf μ (1 / 4 * ((2 * t) / t))) (𝓝[>] 0) (𝓝 (cdf μ (1 / 2))) := by
  intro ρ μ
  have hm : Measurable ρ := measurable_one.indicator measurableSet_Icc
  have he : Function.Even ρ := by
    intro w
    have h : -w ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ↔ w ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [ρ, indicator, h, Pi.one_apply]
  have hμ : μ = volume.restrict (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    withDensity_indicator_one measurableSet_Icc
  let _ : IsProbabilityMeasure (volume.withDensity ρ) := by
    change IsProbabilityMeasure μ
    rw [hμ]
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have h := threshold_normalization ρ hm he id strictMono_id 0
  have hp : μ.real {w | 0 < (0 + 1 / 4 - 0) + w} = 3 / 4 := by
    refine (h.1 (1 / 4)).trans ?_
    change cdf μ (0 + 1 / 4 - 0) = 3 / 4
    rw [cdf_eq_real, measureReal_def, hμ, Measure.restrict_apply measurableSet_Iic]
    have hi : Iic (0 + 1 / 4 - 0 : ℝ) ∩ Icc (-(1 / 2)) (1 / 2) = Icc (-(1 / 2)) (1 / 4) := by
      ext w
      simp only [mem_inter_iff, mem_Icc, mem_Iic]
      constructor
      · rintro ⟨ha, hb, _⟩
        exact ⟨hb, by linarith⟩
      · rintro ⟨ha, hb⟩
        exact ⟨by linarith, ha, by linarith⟩
    rw [hi, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨by simpa [μ] using h.2.1, by simpa using hp, ?_⟩
  have ht := h.2.2.2.1 (1 / 4) (3 / 4) (by norm_num) (by constructor <;> norm_num) hp
  have hl := (ht.2.2 1 (hasDerivAt_id 0) one_pos).1 2 (by norm_num)
  norm_num [μ] at hl ⊢
  exact hl.2

-- `(e ^ q - 1) / q` tends to `log e = 1`.
example (ρ : ℝ → ℝ≥0∞) (hm : Measurable ρ) (he : Function.Even ρ)
    [IsProbabilityMeasure (volume.withDensity ρ)] (x θ p z : ℝ) (hx : 0 < x) (hθ : 0 < θ)
    (hp : p ∈ Ioo (1 / 2) 1) (hz : cdf (volume.withDensity ρ) z = p) :
    Tendsto (fun q : ℝ => (Real.exp 1 ^ q - 1) / q) (𝓝[≠] 0) (𝓝 1) := by
  simpa using (tendsto_log_transducer ρ hm he x θ p z hx hθ hp hz).1 _ (Real.exp_pos 1)

-- The transducer factor of the linear transducer `y ^ 1` is `1`.
example (ρ : ℝ → ℝ≥0∞) (hm : Measurable ρ) (he : Function.Even ρ)
    [IsProbabilityMeasure (volume.withDensity ρ)] (x θ p z : ℝ) (hx : 0 < x) (hθ : 0 < θ)
    (hp : p ∈ Ioo (1 / 2) 1) (hz : cdf (volume.withDensity ρ) z = p) :
    deriv (fun y : ℝ => y ^ (1 : ℝ)) (x + θ) * θ / ((x + θ) ^ (1 : ℝ) - x ^ (1 : ℝ)) = 1 := by
  have h := (tendsto_log_transducer ρ hm he x θ p z hx hθ hp hz).2.2.1 1 one_pos
  have hW : θ / x ≠ 0 := (div_pos hθ hx).ne'
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, add_sub_cancel_left, div_one,
    mul_one] at h ⊢
  rw [h, div_self hW]

-- With pedestal `1` and threshold `e - 1`, the logarithmic transducer factor is `(e - 1) / e`.
example (ρ : ℝ → ℝ≥0∞) (hm : Measurable ρ) (he : Function.Even ρ)
    [IsProbabilityMeasure (volume.withDensity ρ)] (p z : ℝ) (hp : p ∈ Ioo (1 / 2) 1)
    (hz : cdf (volume.withDensity ρ) z = p) :
    deriv Real.log (1 + (Real.exp 1 - 1)) * (Real.exp 1 - 1) /
      (Real.log (1 + (Real.exp 1 - 1)) - Real.log 1) = (Real.exp 1 - 1) / Real.exp 1 := by
  have hθ : 0 < Real.exp 1 - 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have h := (tendsto_log_transducer ρ hm he 1 (Real.exp 1 - 1) p z one_pos hθ hp hz).2.2.2.2
  simp only [div_one, add_sub_cancel, Real.log_exp, mul_one] at h ⊢
  exact h

-- At the threshold, the logarithmic-transducer psychometric function is at the performance level.
example (ρ : ℝ → ℝ≥0∞) (hm : Measurable ρ) (he : Function.Even ρ)
    [IsProbabilityMeasure (volume.withDensity ρ)] (x θ p z : ℝ) (hx : 0 < x) (hθ : 0 < θ)
    (hp : p ∈ Ioo (1 / 2) 1) (hz : cdf (volume.withDensity ρ) z = p) :
    cdf (volume.withDensity ρ)
      (z * ((Real.log (x + θ) - Real.log x) / (Real.log (x + θ) - Real.log x))) = p := by
  have h := ((tendsto_log_transducer ρ hm he x θ p z hx hθ hp hz).2.1 θ hθ.le).2
  dsimp only at h
  have hl : 0 < Real.log (1 + θ / x) := Real.log_pos (by have := div_pos hθ hx; linarith)
  rw [h, div_self hl.ne', mul_one, hz]

