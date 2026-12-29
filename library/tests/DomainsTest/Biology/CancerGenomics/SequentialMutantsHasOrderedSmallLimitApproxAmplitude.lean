/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.SequentialMutantsHasOrderedSmallLimitApproxAmplitude
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for the small-mutation limit of the approximate amplitudes

`mixedRates` has net rates `λ = (1, 1, -1, 2)`, so that its three steps are the three cases of the
constant `κ_n`: type `2` is as fit as the running maximum, type `3` is less fit and type `4` is
fitter, with `r_3 = 2` types at the running maximum, so that the scale of the last mutation rate
carries a logarithm. At `θ = 6` the ordered limit of
`WantedExt.Biology.CancerGenomics.SequentialMutantsWanted.hasOrderedSmallLimit_approxAmplitude`
is `(1 + π)⁻¹`, and the bare exponential law of the first amplitude would give `(1 + 12)⁻¹`.

For one mutation the ordered limit is a one-variable limit, stated for all rates with `β_1 < α_1`.
For `jumpRates`, with `λ = (1, 2)`, this limit shows that the scaled amplitude neither vanishes nor
escapes to infinity: its Laplace transform at `θ = 6` is eventually between `1 / 8` and `1 / 7`.
-/

open MeasureTheory Filter Topology Real Finset
open Domains.Biology.CancerGenomics.SequentialMutants
open WantedExt.Biology.CancerGenomics.SequentialMutantsWanted

open scoped NNReal

namespace DomainsTest.Biology.CancerGenomics.SequentialMutantsHasOrderedSmallLimitApproxAmplitude

/-! ### A chain through the three cases -/

/-- Division rates `(2, 2, 1, 3)` and death rates `(1, 1, 2, 1)`. -/
private def mixedRates : Rates where
  α i := if i = 1 ∨ i = 2 then 2 else if i = 3 then 1 else 3
  β i := if i = 3 then 2 else 1
  ν _ := 0

private lemma net_one : netRate mixedRates 1 = 1 := by norm_num [netRate, mixedRates]

private lemma net_two : netRate mixedRates 2 = 1 := by norm_num [netRate, mixedRates]

private lemma net_three : netRate mixedRates 3 = -1 := by norm_num [netRate, mixedRates]

private lemma net_four : netRate mixedRates 4 = 2 := by norm_num [netRate, mixedRates]

private lemma max_one : runMax mixedRates 1 = 1 := by rw [runMax_one, net_one]

private lemma max_two : runMax mixedRates 2 = 1 := by
  rw [runMax_succ, max_one, net_two, max_self]

private lemma max_three : runMax mixedRates 3 = 1 := by
  rw [runMax_succ, max_two, net_three]
  norm_num

private lemma max_four : runMax mixedRates 4 = 2 := by
  rw [runMax_succ, max_three, net_four]
  norm_num

private lemma count_one : maxCount mixedRates 1 = 1 := by
  rw [maxCount, Icc_self, max_one, filter_singleton, net_one]
  simp

private lemma count_three : maxCount mixedRates 3 = 2 := by
  rw [maxCount_succ_of_lt mixedRates (by rw [max_two, net_three]; norm_num),
    maxCount_succ_of_eq mixedRates (by rw [max_one, net_two]), count_one]

-- Type `2` is as fit as the running maximum.
private lemma kappa_one : kappa mixedRates 1 = 1 := by
  rw [kappa, max_one, net_two, count_one]
  norm_num

-- Type `3` is less fit than the running maximum.
private lemma kappa_two : kappa mixedRates 2 = 1 / 2 := by
  rw [kappa, max_two, net_three]
  norm_num

-- Type `4` is fitter than the running maximum, which two earlier types attain.
private lemma kappa_three : kappa mixedRates 3 = √(2 / 3) * (π / 2) := by
  rw [kappa, max_three, net_four, count_three]
  have hα : ((mixedRates.α 4 : ℝ≥0) : ℝ) = 3 := by norm_num [mixedRates]
  have hsin : sin (1 / 2 * π) = 1 := by rw [one_div_mul_eq_div, sin_pi_div_two]
  norm_num [hα, sqrt_eq_rpow, hsin]
  ring

/-- The three-fold limit at `θ = 6` is `(1 + π)⁻¹`. -/
example : HasOrderedSmallLimit (fun ν => ∫ ω, exp (-(6 *
    cumulativeScale { mixedRates with ν := ν } 3 *
      approxAmplitude { mixedRates with ν := ν } 4 ω)) ∂approxMeasure mixedRates) 3
    (1 + π)⁻¹ := by
  have h := hasOrderedSmallLimit_approxAmplitude mixedRates
    (by norm_num [mixedRates]) 3 (θ := 6) (by norm_num)
  have hI : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hα : ((mixedRates.α 1 : ℝ≥0) : ℝ) = 2 := by norm_num [mixedRates]
  have hs : √6 * √(2 / 3) = 2 := by
    rw [← sqrt_mul (by norm_num), show (6 : ℝ) * (2 / 3) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have hval : (1 + ((mixedRates.α 1 : ℝ≥0) : ℝ) / netRate mixedRates 1 *
      (6 : ℝ) ^ (runMax mixedRates 1 / runMax mixedRates (3 + 1)) *
        ∏ i ∈ Icc 1 3, kappa mixedRates i ^ (runMax mixedRates 1 / runMax mixedRates i)) =
      1 + π := by
    rw [hI, prod_insert (by decide), prod_insert (by decide), prod_singleton, hα, net_one,
      max_one, max_two, max_three, max_four, kappa_one, kappa_two, kappa_three, div_one, div_one,
      rpow_one, rpow_one, rpow_one, ← sqrt_eq_rpow]
    linear_combination π / 2 * hs
  rwa [hval] at h

/-! ### One mutation -/

/-- With one mutation the ordered limit is a limit in the mutation rate `ν_1`. -/
private theorem tendsto_one (p : Rates) (h1 : p.β 1 < p.α 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (ν : ℕ → ℝ≥0) :
    Tendsto (fun v : ℝ≥0 => ∫ ω, exp (-(θ *
      cumulativeScale { p with ν := Function.update ν 1 v } 1 *
        approxAmplitude { p with ν := Function.update ν 1 v } 2 ω)) ∂approxMeasure p) (𝓝[>] 0)
      (𝓝 (1 + (p.α 1 : ℝ) / netRate p 1 * θ ^ (runMax p 1 / runMax p 2) * kappa p 1)⁻¹) := by
  obtain ⟨G, hG, hG0, hlim⟩ := hasOrderedSmallLimit_approxAmplitude p h1 1 hθ
  have h := hlim 1 le_rfl le_rfl ν fun i hi hi' => absurd hi' (by omega)
  rw [hG, Nat.sub_self, hG0, Icc_self, prod_singleton, div_self (runMax_pos p h1 1).ne',
    rpow_one] at h
  exact h

/-- Division rates `(2, 3, 3, …)` and death rate `1`: type `2` is fitter than type `1`. -/
private def jumpRates : Rates where
  α i := if i = 1 then 2 else 3
  β _ := 1
  ν _ := 0

private lemma jump_max_one : runMax jumpRates 1 = 1 := by
  rw [runMax_one]
  norm_num [netRate, jumpRates]

private lemma jump_net_two : netRate jumpRates 2 = 2 := by norm_num [netRate, jumpRates]

private lemma jump_max_two : runMax jumpRates 2 = 2 := by
  rw [runMax_succ, jump_max_one, jump_net_two]
  norm_num

private lemma jump_kappa : kappa jumpRates 1 = √(2 / 3) * (π / 2) := by
  have hc : maxCount jumpRates 1 = 1 := by
    rw [maxCount, Icc_self, jump_max_one, filter_singleton]
    norm_num [netRate, jumpRates]
  have hα : ((jumpRates.α 2 : ℝ≥0) : ℝ) = 3 := by norm_num [jumpRates]
  have hsin : sin (1 / 2 * π) = 1 := by rw [one_div_mul_eq_div, sin_pi_div_two]
  rw [kappa, jump_max_one, jump_net_two, hc]
  norm_num [hα, sqrt_eq_rpow, hsin]
  ring

private lemma jump_value : 1 + ((jumpRates.α 1 : ℝ≥0) : ℝ) / netRate jumpRates 1 *
    (6 : ℝ) ^ (runMax jumpRates 1 / runMax jumpRates 2) * kappa jumpRates 1 = 1 + 2 * π := by
  have hα : ((jumpRates.α 1 : ℝ≥0) : ℝ) = 2 := by norm_num [jumpRates]
  have hs : √6 * √(2 / 3) = 2 := by
    rw [← sqrt_mul (by norm_num), show (6 : ℝ) * (2 / 3) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  rw [hα, ← runMax_one, jump_max_one, jump_max_two, jump_kappa, div_one, ← sqrt_eq_rpow]
  linear_combination π * hs

/-- For `jumpRates` (where type `2` is fitter than type `1`), the Laplace transform at `θ = 6` of
the scaled amplitude tends to `(1 + 2 π)⁻¹`, so for small mutation rates it lies in `(1/8, 1/7)`. -/
example (ν : ℕ → ℝ≥0) : ∀ᶠ v : ℝ≥0 in 𝓝[>] 0, ∫ ω, exp (-(6 *
    cumulativeScale { jumpRates with ν := Function.update ν 1 v } 1 *
      approxAmplitude { jumpRates with ν := Function.update ν 1 v } 2 ω)) ∂approxMeasure jumpRates ∈
        Set.Ioo (1 / 8) (1 / 7) := by
  have h := tendsto_one jumpRates (by norm_num [jumpRates]) (θ := 6) (by norm_num) ν
  rw [jump_value] at h
  refine h.eventually (Ioo_mem_nhds ?_ ?_)
  · rw [one_div]
    exact inv_strictAnti₀ (by positivity) (by linarith [pi_lt_d2])
  · rw [one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith [pi_gt_three])

end DomainsTest.Biology.CancerGenomics.SequentialMutantsHasOrderedSmallLimitApproxAmplitude
