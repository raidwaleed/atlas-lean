/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MoranEffect
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mean and variance of a sum of correlated Bernoulli variables

## Main results

* `mean_and_variance`: for Bernoulli variables $B_1, \dots, B_n$ with a common success probability
  $p \in (0, 1)$ and pairwise correlations $\rho_{ij}$, their sum $X$ has mean $np$ and variance
  $np(1 - p) + p(1 - p)\sum_{i \ne j}\rho_{ij}$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.Ecology.MoranEffectWanted (correlation)

namespace Domains.Biology.Epidemiology.CorrelatedBernoulliSum

/-- **Mean and variance of a correlated Bernoulli sum.** Let $B_1, \dots, B_n$ be random
variables on a probability space, each taking the values $0$ and $1$ almost surely, with
$\Pr(B_i = 1) = p$ for a common $p$ with $0 < p < 1$: each $B_i$ is Bernoulli with success
probability $p$. Let $X = B_1 + \dots + B_n$, and for $i \ne j$ let $\rho_{ij}$ be the correlation
of $B_i$ and $B_j$: their covariance divided by
$\sqrt{\operatorname{Var} B_i \operatorname{Var} B_j}$. Then $\mathbb E X = np$ and

$$\operatorname{Var} X = np(1 - p) + p(1 - p)\sum_{i \ne j}\rho_{ij}.$$

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`epidemic-inference-and-testing/inference-from-surveillance-data/complexity-of-infection/`
`mean-and-variance-of-a-correlated-bernoulli-sum.md`, which credits [K. Galinsky, C. Valim,
A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust, M. L. Baniecki, D. Ndiaye,
R. F. Daniels, D. L. Hartl, et al., *COIL: a methodology for evaluating malarial complexity of
infection using likelihood from single nucleotide polymorphism data* (Discussion (expected value
and variance of a sum of correlated Bernoulli variables))][galinsky2015coil] (not read;
unverified). -/
theorem mean_and_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {B : Fin n → Ω → ℝ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hB : ∀ i, Measurable (B i)) (h01 : ∀ i, ∀ᵐ ω ∂μ, B i ω = 0 ∨ B i ω = 1)
    (hP : ∀ i, μ.real {ω | B i ω = 1} = p) :
    μ[fun ω => ∑ i, B i ω] = n * p ∧
      Var[fun ω => ∑ i, B i ω; μ] =
        n * p * (1 - p) +
          p * (1 - p) * ∑ i, ∑ j ∈ Finset.univ.erase i, correlation (B i) (B j) μ := by
  -- Each `B i` is the indicator of `{B i = 1}` almost surely, so its mean and the mean of its
  -- square are `p`, and its variance is `p (1 - p)`. As `p (1 - p) > 0`, each correlation is the
  -- covariance divided by `p (1 - p)`, and the variance of the sum is the sum of all covariances.
  have hmean (i) : μ[B i] = p := by
    have hind : B i =ᵐ[μ] {ω | B i ω = 1}.indicator 1 := by
      filter_upwards [h01 i] with ω hω
      rcases hω with h | h <;> simp [Set.indicator, h]
    have hset : MeasurableSet {ω | B i ω = 1} := hB i (measurableSet_singleton 1)
    rw [integral_congr_ae hind, integral_indicator_one hset, hP i]
  have hsq (i) : μ[B i ^ 2] = p := by
    have hsq' : B i ^ 2 =ᵐ[μ] B i := by
      filter_upwards [h01 i] with ω hω
      rcases hω with h | h <;> simp [h]
    rw [integral_congr_ae hsq', hmean i]
  have hmem (i) : MemLp (B i) 2 μ := by
    refine MemLp.of_bound (hB i).aestronglyMeasurable 1 ?_
    filter_upwards [h01 i] with ω hω
    rcases hω with h | h <;> simp [h]
  have hvar (i) : Var[B i; μ] = p * (1 - p) := by
    rw [variance_eq_sub (hmem i), hsq i, hmean i]
    ring
  have hpq : 0 < p * (1 - p) := mul_pos hp.1 (by linarith [hp.2])
  have hcorr (i j) : cov[B i, B j; μ] = p * (1 - p) * correlation (B i) (B j) μ := by
    simp only [correlation, hvar i, hvar j, Real.sqrt_mul_self hpq.le]
    rw [mul_div_cancel₀ _ hpq.ne']
  refine ⟨?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => (hmem i).integrable one_le_two]
    simp [hmean]
  · have hrow (i) : ∑ j, cov[B i, B j; μ] =
        p * (1 - p) + ∑ j ∈ Finset.univ.erase i, p * (1 - p) * correlation (B i) (B j) μ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), covariance_self (hB i).aemeasurable,
        hvar i]
      simp_rw [hcorr]
    rw [variance_fun_sum hmem]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.mul_sum]
    simp
    ring

end Domains.Biology.Epidemiology.CorrelatedBernoulliSum
