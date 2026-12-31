/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.Statistics.Survival.ProcessInference

/-!
# Upper tails of a scaled chi-square law

`MathlibExt.scaled_chi_square_tail_strict` compares strict rejection probabilities at a fixed
positive cutoff and gives their limit under convergence in distribution.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace MathlibExt

open Probability.Statistics.ProcessInference

/-- **Upper tails of a scaled chi-square law.** Let `Z` have the chi-square law with `k ≥ 1`
degrees of freedom on a probability space, that is, the gamma law of shape `k / 2` and rate
`1 / 2`. For each fixed cutoff `c > 0`, the probability of `a * Z > c` strictly increases with
`a > 0` and equals the probability of `Z > c / a`. It exceeds the unscaled tail for `a > 1`
and is smaller for `a < 1`. If real random variables `W n` on a possibly different probability
space converge in distribution to `a * Z`, their probabilities of exceeding `c` converge to
the probability of `Z > c / a`. -/
public theorem scaled_chi_square_tail_strict {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {k : ℕ} {c : ℝ} (hZ : HasLaw Z (chiSquareMeasure k) μ)
    (hk : 1 ≤ k) (hc : 0 < c) :
    let tail := fun a : ℝ ↦ μ.real {ω | c < a * Z ω}
    StrictMonoOn tail (Ioi 0) ∧ ∀ a : ℝ, 0 < a →
      tail a = μ.real {ω | c / a < Z ω} ∧
      (1 < a → μ.real {ω | c < Z ω} < tail a) ∧
      (a < 1 → tail a < μ.real {ω | c < Z ω}) ∧
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
        {W : ℕ → Ω' → ℝ}, TendstoInDistribution W atTop (fun ω ↦ a * Z ω) (fun _ ↦ ν) μ →
        Tendsto (fun n ↦ ν.real {ω | c < W n ω}) atTop (𝓝 (μ.real {ω | c / a < Z ω})) := by
  intro tail
  have hscale (a : ℝ) (ha : 0 < a) : tail a = μ.real {ω | c / a < Z ω} := by
    simp only [tail, div_lt_iff₀' ha]
  have htail (a : ℝ) (ha : 0 < a) : tail a = (chiSquareMeasure k).real (Ioi (c / a)) :=
    (hscale a ha).trans (hZ.measureReal_eq (p := fun x ↦ c / a < x) measurableSet_Ioi)
  have hmono : StrictMonoOn tail (Ioi 0) := by
    have : IsProbabilityMeasure (chiSquareMeasure k) := isProbabilityMeasure_chiSquareMeasure hk
    intro a ha b hb hab
    have hlt := div_lt_div_of_pos_left hc (mem_Ioi.mp ha) hab
    rw [htail a ha, htail b hb, ← sub_pos,
      ← measureReal_sdiff (Ioi_subset_Ioi hlt.le) measurableSet_Ioi, Ioi_sdiff_Ioi, measureReal_def]
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    rw [chiSquareMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioc,
      setLIntegral_pos_iff (measurable_gammaPDF _ _)]
    have hvol : 0 < volume (Ioc (c / b) (c / a)) := by
      rw [Real.volume_Ioc, ENNReal.ofReal_pos]
      exact sub_pos.mpr hlt
    refine hvol.trans_le (measure_mono fun x hx ↦ ⟨?_, hx⟩)
    have hx' := (div_pos hc (mem_Ioi.mp hb)).trans hx.1
    have hk' : 0 < k := hk
    exact (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos (by positivity) (by norm_num) hx')).ne'
  refine ⟨hmono, fun a ha ↦ ⟨hscale a ha, ?_, ?_, ?_⟩⟩
  · intro h
    simpa only [tail, one_mul] using hmono one_pos ha h
  · intro h
    simpa only [tail, one_mul] using hmono ha one_pos h
  · intro Ω' _ ν _ W hW
    rw [← hscale a ha]
    refine tendsto_measureReal_preimage_of_tendstoInDistribution hW measurableSet_Ioi ?_
    rw [frontier_Ioi, Measure.map_apply_of_aemeasurable hW.aemeasurable_limit
      (measurableSet_singleton c)]
    have heq : (fun ω ↦ a * Z ω) ⁻¹' {c} = {ω | Z ω = c / a} := by
      ext ω
      simp [eq_div_iff ha.ne', mul_comm _ a]
    rw [heq, hZ.measure_eq (p := fun x ↦ x = c / a) (measurableSet_singleton _)]
    exact chiSquareMeasure_singleton _ _

end MathlibExt
