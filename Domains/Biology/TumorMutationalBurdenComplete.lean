/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.DetectionPower
public import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace WantedExt.Biology.TumorMutationalBurdenWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- **Binomial sampling error of panel-based tumor mutational burden.** TMB counts somatic
coding base substitutions and short indels per megabase. Under independent mutation events
with per-base probability `p = τ / 10^6`, a panel of `m > 0` megabases examines exactly the
integer number `n = 10^6 * m` of bases. Its mutation count has law `Bin(ℝ, n, p)` and its
TMB estimator is `M / m`. For true TMB `τ > 0`, the estimator is unbiased, has variance
`τ * (1 - τ / 10^6) / m`, and has coefficient of variation
`sqrt (1 - τ / 10^6) / sqrt (τ * m)`.

The success probability `p` lies in `[0, 1]`, which forces `τ ≤ 10^6`.
The small-probability approximations `Var ≈ τ / m` and `CV ≈ 1 / sqrt (τ * m)` are stated
as relative-error bounds: for every tolerance `ε ≥ 0`, if `p ≤ ε`, each relative error
is at most `ε`. The exact CV formula gives inverse-square-root dependence on panel size
for fixed TMB; the approximate formula has that dependence on the expected count `τ * m`.
The source's observations near half a megabase concern simulated panels.

Source: Z. R. Chalmers et al., "Analysis of 100,000 human cancer genomes reveals the landscape
of tumor mutational burden", Genome Medicine 9 (2017), 34, Methods, "WES analysis of TCGA data"
and "Tumor mutational burden", https://doi.org/10.1186/s13073-017-0424-2. -/
theorem binomial_sampling_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : Ω → ℝ)
    (n : ℕ) (τ m : ℝ) (p : I) (hτ : 0 < τ) (hm : 0 < m)
    (hn : (n : ℝ) = 10 ^ 6 * m) (hp : (p : ℝ) = τ / 10 ^ 6)
    (hM : HasLaw M Bin(ℝ, n, p) P) :
    let tmb := fun ω => M ω / m
    let v := Var[tmb; P]
    let cv := Real.sqrt v / τ
    (∀ k : ℕ, P.real {ω | M ω = (k : ℝ)} =
      MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf n (τ / 10 ^ 6) k) ∧
    (∫ ω, tmb ω ∂P) = τ ∧
    v = τ * (1 - τ / 10 ^ 6) / m ∧
    cv = Real.sqrt ((1 - τ / 10 ^ 6) / (τ * m)) ∧
    cv = Real.sqrt (1 - τ / 10 ^ 6) / Real.sqrt (τ * m) ∧
    (∀ ε : ℝ, 0 ≤ ε → τ / 10 ^ 6 ≤ ε →
      |v / (τ / m) - 1| ≤ ε ∧
      |cv / (1 / Real.sqrt (τ * m)) - 1| ≤ ε) := by
  dsimp only
  have hq0 : 0 < τ / 10 ^ 6 := by positivity
  have hq1 : τ / 10 ^ 6 ≤ 1 := hp ▸ p.2.2
  have h1q : 0 ≤ 1 - τ / 10 ^ 6 := sub_nonneg.mpr hq1
  have hpmf : ∀ k : ℕ, P.real {ω | M ω = (k : ℝ)} =
      MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf n (τ / 10 ^ 6) k := by
    intro k
    have hpre : P {ω | M ω = (k : ℝ)} = Bin(ℝ, n, p) {(k : ℝ)} := by
      rw [← hM.map_eq, Measure.map_apply_of_aemeasurable hM.aemeasurable
        (measurableSet_singleton _)]
      rfl
    rw [measureReal_def, hpre, ← measureReal_def, map_cast_binomial_real_singleton,
      MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf, hp]
  have hmean : (∫ ω, M ω / m ∂P) = τ := by
    rw [integral_div, integral_of_hasLaw_binomial hM, hp, hn]
    field_simp [hm.ne']
  have hvar : Var[fun ω => M ω / m; P] = τ * (1 - τ / 10 ^ 6) / m := by
    have hfun : (fun ω => M ω / m) = (fun ω => M ω * m⁻¹) := by
      funext ω
      rw [div_eq_mul_inv]
    rw [hfun, variance_mul_const, variance_of_hasLaw_binomial hM, hn, hp]
    field_simp [hm.ne']
  have hcv1 : Real.sqrt Var[fun ω => M ω / m; P] / τ =
      Real.sqrt ((1 - τ / 10 ^ 6) / (τ * m)) := by
    rw [hvar]
    have hnum : 0 ≤ τ * (1 - τ / 10 ^ 6) / m := by positivity
    calc
      Real.sqrt (τ * (1 - τ / 10 ^ 6) / m) / τ
          = Real.sqrt (τ * (1 - τ / 10 ^ 6) / m) / Real.sqrt (τ ^ 2) := by
            rw [Real.sqrt_sq hτ.le]
      _ = Real.sqrt (τ * (1 - τ / 10 ^ 6) / m / τ ^ 2) := (Real.sqrt_div hnum _).symm
      _ = Real.sqrt ((1 - τ / 10 ^ 6) / (τ * m)) := by
            congr 1
            field_simp [hτ.ne', hm.ne']
  have hcv2 : Real.sqrt Var[fun ω => M ω / m; P] / τ =
      Real.sqrt (1 - τ / 10 ^ 6) / Real.sqrt (τ * m) := by
    rw [hcv1, Real.sqrt_div h1q]
  have herr : ∀ ε : ℝ, 0 ≤ ε → τ / 10 ^ 6 ≤ ε →
      |Var[fun ω => M ω / m; P] / (τ / m) - 1| ≤ ε ∧
      |(Real.sqrt Var[fun ω => M ω / m; P] / τ) / (1 / Real.sqrt (τ * m)) - 1| ≤ ε := by
    intro ε _ hqε
    constructor
    · rw [hvar]
      have hrat : τ * (1 - τ / 10 ^ 6) / m / (τ / m) - 1 = -(τ / 10 ^ 6) := by
        field_simp [hτ.ne', hm.ne']
        ring
      rw [hrat, abs_neg, abs_of_pos hq0]
      exact hqε
    · rw [hcv2]
      have hsq_pos : 0 < Real.sqrt (τ * m) := Real.sqrt_pos.mpr (mul_pos hτ hm)
      have hrat : Real.sqrt (1 - τ / 10 ^ 6) / Real.sqrt (τ * m) / (1 / Real.sqrt (τ * m)) =
          Real.sqrt (1 - τ / 10 ^ 6) := by
        field_simp [hsq_pos.ne']
      rw [hrat]
      have hle1 : Real.sqrt (1 - τ / 10 ^ 6) ≤ 1 := by
        rw [Real.sqrt_le_one]
        linarith
      have hge : 1 - τ / 10 ^ 6 ≤ Real.sqrt (1 - τ / 10 ^ 6) := by
        calc
          1 - τ / 10 ^ 6 = Real.sqrt ((1 - τ / 10 ^ 6) ^ 2) := (Real.sqrt_sq h1q).symm
          _ ≤ Real.sqrt (1 - τ / 10 ^ 6) := by
            apply Real.sqrt_le_sqrt
            nlinarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
      linarith
  exact ⟨hpmf, hmean, hvar, hcv1, hcv2, herr⟩

end WantedExt.Biology.TumorMutationalBurdenWanted
