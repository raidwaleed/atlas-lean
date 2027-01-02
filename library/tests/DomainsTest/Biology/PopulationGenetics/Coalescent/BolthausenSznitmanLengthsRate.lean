/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengthsRate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Tests for the rates of the Bolthausen–Sznitman branch lengths

Corollaries of `Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengths.`
`rate_internalLength_externalLength`: a bound at the sample sizes `3 ^ k ^ 2`, the convergence in
probability of the internal length, and the convergence in distribution of the number of external
mutations.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
open Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengths

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengthsRate

/-- For samples of `n = 3 ^ k ^ 2` genes, the probability that the rescaled internal length is at
least `1 / 2` away from `1` is at most a constant times `1 / k`. -/
example : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, inputMeasure volume (3 ^ k ^ 2)
    {ω | 1 / 2 ≤ |Real.log (3 ^ k ^ 2 : ℕ) ^ 2 / (3 ^ k ^ 2 : ℕ) *
      (internalLength volume (3 ^ k ^ 2) ω).toReal - 1|} ≤ ENNReal.ofReal (C / k) := by
  obtain ⟨ν, -, -, h⟩ := rate_internalLength_externalLength 0
  obtain ⟨C, hC, hn⟩ := h (1 / 2) (by norm_num)
  have hk : Tendsto (fun k : ℕ => 3 ^ k ^ 2) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 3)).comp
      (tendsto_pow_atTop two_ne_zero)
  refine ⟨C, ?_⟩
  filter_upwards [hk.eventually hn, eventually_gt_atTop 0] with k hk hk0
  refine hk.1.trans (ENNReal.ofReal_le_ofReal ?_)
  have hk1 : (0 : ℝ) < k := by exact_mod_cast hk0
  have h1 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le
  gcongr
  refine Real.le_sqrt_of_sq_le ?_
  push_cast
  rw [Real.log_pow]
  push_cast
  nlinarith [sq_nonneg (k : ℝ)]

/-- The bound on the deviation probabilities gives the convergence in probability. -/
example {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n : ℕ => inputMeasure volume n
    {ω | ε ≤ |Real.log n ^ 2 / n * (internalLength volume n ω).toReal - 1|}) atTop (𝓝 0) := by
  obtain ⟨ν, -, -, h⟩ := rate_internalLength_externalLength 0
  obtain ⟨C, -, hn⟩ := h ε hε
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (C / Real.sqrt (Real.log n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := C)).div_atTop
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) (hn.mono fun n hn => hn.1)

/-- The bound on the characteristic functions gives the convergence in distribution. -/
example (μ : ℝ≥0) : ∃ ν : ProbabilityMeasure ℝ, TendstoInDistribution
    (fun (n : ℕ) p => Real.log n ^ 2 / n * (p.2.2 : ℝ) - μ * Real.log n -
      μ * Real.log (Real.log n))
    atTop (fun z => μ * (z - 1)) (fun n => mutationMeasure volume n μ) (ν : Measure ℝ) := by
  obtain ⟨ν, -, h, -⟩ := rate_internalLength_externalLength μ
  refine ⟨ν, TendstoInDistribution.of_tendsto_charFun (fun n => ?_) (by fun_prop) fun t => ?_⟩
  · exact Measurable.aemeasurable (by fun_prop)
  · obtain ⟨C, -, hn⟩ := h t
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (hn.mono fun n hn => hn.2.2.2)
      ((tendsto_const_nhds (x := C)).div_atTop
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

end DomainsTest.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengthsRate
