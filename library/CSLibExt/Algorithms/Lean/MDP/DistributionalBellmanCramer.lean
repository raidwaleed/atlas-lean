/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.CramerDistance
public import CSLibExt.Algorithms.Lean.MDP.QuantileFixedPoint
import CSLibExt.Algorithms.Lean.MDP.DistributionalQLambda
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# The distributional Bellman operator in the Cramér distance

The distributional Bellman operator $\mathcal{T}^\pi$ maps a family $\eta$ of laws of returns, one
for each state–action pair, to the family of laws of $R + \gamma G'$, where the reward $R$ and the
next state $X'$ follow the kernel, the next action $A'$ follows the policy and $G'$ follows
$\eta(X', A')$ (`QuantileFixedPoint.distBellman`). How much does it shrink the Cramér distance
$\ell_2$, the $L^2$ distance between distribution functions? By the factor $\sqrt{\gamma}$, in the
supremum over the pairs, for every kernel and with no moment condition on the rewards.

**Setting.** $\mathcal{X}$ and $\mathcal{A}$ are finite sets of states and actions, the states with
measurable singletons; $\mathsf{p}$ is a reward–transition kernel, $\pi$ a stochastic policy and
$\gamma \ge 0$; $\bar\ell_2(\eta, \mu) = \sup_{(x, a)} \ell_2(\eta(x, a), \mu(x, a))$ is the
supremum Cramér metric (`supCramerDistance`).

* `cdf_distBellman`: for $\gamma > 0$, the distribution function of $(\mathcal{T}^\pi \eta)(x, a)$
  at $t$ is the average, with the weights $P(x' \mid x, a) \, \pi(a' \mid x')$, of
  $\int F_{\eta(x', a')}((t - r)/\gamma) \, \rho_{x, a, x'}(dr)$.
* `cramerDistance_sq_distBellman_le`: for $\gamma > 0$,
  $\ell_2^2((\mathcal{T}^\pi \eta)(x, a), (\mathcal{T}^\pi \mu)(x, a))$ is at most
  $\gamma \, \bar\ell_2^2(\eta, \mu)$.
* `supCramerDistance_distBellman_le`:
  $\bar\ell_2(\mathcal{T}^\pi \eta, \mathcal{T}^\pi \mu) \le \sqrt{\gamma} \, \bar\ell_2(\eta, \mu)$
  in $[0, \infty]$.

**Reading.** For $0 \le \gamma < 1$ the operator is a contraction in $\bar\ell_2$, whatever the
dependence between the reward and the next state. Nothing is claimed for $\gamma < 0$.

## Implementation notes

For $\gamma > 0$ the distribution function of a component is an average, with total weight $1$, of
the functions $r \mapsto F_{\eta(x', a')}((t - r)/\gamma)$. Jensen's inequality at each $t$, an
exchange of the integrals in $t$ and $r$, and the change of variables $t' = (t - r)/\gamma$, which
multiplies the integral in $t$ by $\gamma$, give the bound for each pair.

## References

* M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
  Distributional Reinforcement Learning*, AISTATS 2018.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Statistics.MallowsMetric
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.Probability.CramerDistance
open scoped ENNReal NNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.DistributionalBellmanCramer

open Simplex ReturnDistribution QuantileFixedPoint
open Cslib.Algorithms.Lean.MarkovDecision.DistributionalQLambda (map_affine)

variable {X A : Type*} [MeasurableSpace X]

-- The Lebesgue integral of `g ((t - r) / γ)` over `t` is `γ` times that of `g`.
private lemma lintegral_comp_affine (g : ℝ → ℝ≥0∞) {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    ∫⁻ t, g ((t - r) / γ) = ENNReal.ofReal γ * ∫⁻ s, g s := by
  have he : MeasurableEmbedding fun t : ℝ => (t - r) / γ := by
    simp only [sub_eq_add_neg, div_eq_mul_inv]
    exact (measurableEmbedding_mulRight₀ (inv_ne_zero hγ.ne')).comp
      (measurableEmbedding_addRight (-r))
  rw [← he.lintegral_map, map_affine r hγ, lintegral_smul_measure, smul_eq_mul]

-- The convolution of two laws gives `(-∞, t]` the mass `∫ ν(-∞, t - r] ρ(dr)`.
private lemma conv_Iic (ρ ν : Measure ℝ) [SFinite ν] (t : ℝ) :
    (ρ ∗ ν) (Iic t) = ∫⁻ r, ν (Iic (t - r)) ∂ρ := by
  rw [← lintegral_indicator_one measurableSet_Iic,
    Measure.lintegral_conv (measurable_one.indicator measurableSet_Iic)]
  refine lintegral_congr fun r ↦ ?_
  have e : (fun y ↦ (Iic t).indicator (1 : ℝ → ℝ≥0∞) (r + y)) = (Iic (t - r)).indicator 1 := by
    funext y
    by_cases h : y ≤ t - r
    · rw [indicator_of_mem (show r + y ∈ Iic t from by simp; linarith),
        indicator_of_mem (show y ∈ Iic (t - r) from h)]
      rfl
    · rw [indicator_of_notMem (show r + y ∉ Iic t from by simp; linarith),
        indicator_of_notMem (show y ∉ Iic (t - r) from h)]
  rw [e, lintegral_indicator_one measurableSet_Iic]

-- Scaling by `γ > 0` moves `(-∞, u]` to `(-∞, u / γ]`.
private lemma map_mul_Iic (ν : Measure ℝ) {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    (ν.map (γ * ·)) (Iic u) = ν (Iic (u / γ)) := by
  rw [Measure.map_apply (measurable_const_mul γ) measurableSet_Iic]
  congr 1
  ext s
  simp only [mem_preimage, mem_Iic, le_div_iff₀ hγ]
  rw [mul_comm]

-- The weights of the next pairs, as real numbers, sum to one.
private lemma sum_pairWeight_real [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) (x : X) (a : A) :
    ∑ p, (pairWeight κ π x a p : ℝ) = 1 := by
  rw [← NNReal.coe_sum, sum_pairWeight, NNReal.coe_one]

-- A distribution function composed with an affine map is measurable.
private lemma measurable_cdf_comp (ν : Measure ℝ) {γ : ℝ} (t : ℝ) :
    Measurable fun r ↦ cdf ν ((t - r) / γ) :=
  (cdf ν).mono.measurable.comp ((measurable_const.sub measurable_id).div_const γ)

/-- **Let $\mathcal{X}$ and $\mathcal{A}$ be finite sets of states and actions, $\mathcal{X}$ a
measurable space with measurable singletons, $\mathsf{p}$ a reward–transition kernel (for each pair
$(x, a)$ a joint law $\mathsf{p}(\cdot \mid x, a)$ of the reward and the next state, with transition
probabilities $P(x' \mid x, a)$) and $\pi$ a stochastic policy; the distributional Bellman operator
$\mathcal{T}^\pi$ with discount $\gamma$ sends a return-distribution function $\eta$, a family of
Borel probability measures on $\mathbb{R}$ indexed by the pairs, to the family of laws of
$R + \gamma G'$, where $(R, X')$ has the law $\mathsf{p}(\cdot \mid x, a)$, $A'$ the law
$\pi(\cdot \mid X')$ and $G'$ the law $\eta(X', A')$. Let $\gamma > 0$. For every
return-distribution function $\eta$, every pair $(x, a)$ and every real $t$, the distribution
function of $(\mathcal{T}^\pi \eta)(x, a)$ at $t$ is the sum over the next pairs $(x', a')$ of
$P(x' \mid x, a) \, \pi(a' \mid x') \, I(x', a')$ with
$I(x', a') = \int F_{\eta(x', a')}((t - r)/\gamma) \, \rho_{x, a, x'}(dr)$, where $F_\nu$ is the
distribution function of $\nu$ and $\rho_{x, a, x'}$ is the conditional law of the reward given the
next state $x'$, the point mass at $0$ when $P(x' \mid x, a) = 0$.**

Source: derived here. -/
theorem cdf_distBellman [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) {γ : ℝ} (hγ : 0 < γ)
    (η : ReturnDistribution X A) (x : X) (a : A) (t : ℝ) :
    cdf (distBellman κ π γ η x a : Measure ℝ) t =
      ∑ p, (pairWeight κ π x a p : ℝ) *
        ∫ r, cdf (η p.1 p.2 : Measure ℝ) ((t - r) / γ) ∂(nextRewardLaw κ x a p.1 : Measure ℝ) := by
  rw [cdf_eq_real, measureReal_def]
  simp only [distBellman, toMeasure_mixture, toMeasure_conv, ProbabilityMeasure.toMeasure_map,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.toReal_sum fun p _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, conv_Iic]
  congr 1
  simp_rw [map_mul_Iic _ hγ, ← ofReal_cdf]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun r ↦ cdf_nonneg _ _)
    (measurable_cdf_comp _ t).aestronglyMeasurable]

-- For a probability measure, the square of the integral of a bounded measurable function is at
-- most the integral of its square.
private lemma sq_integral_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {g : ℝ → ℝ}
    (hg : Measurable g) (hb : ∀ r, |g r| ≤ 1) : (∫ r, g r ∂ρ) ^ 2 ≤ ∫ r, g r ^ 2 ∂ρ := by
  have hm : MemLp g 2 ρ := MemLp.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hb r)
  have h := variance_nonneg g ρ
  rw [variance_eq_sub hm] at h
  simpa [Pi.pow_apply] using h

/-- **Let $\mathcal{X}$ and $\mathcal{A}$ be finite sets of states and actions, $\mathcal{X}$ a
measurable space with measurable singletons, $\mathsf{p}$ a reward–transition kernel (for each pair
$(x, a)$ a joint law $\mathsf{p}(\cdot \mid x, a)$ of the reward and the next state, with transition
probabilities $P(x' \mid x, a)$) and $\pi$ a stochastic policy; the distributional Bellman operator
$\mathcal{T}^\pi$ with discount $\gamma$ sends a return-distribution function $\eta$, a family of
Borel probability measures on $\mathbb{R}$ indexed by the pairs, to the family of laws of
$R + \gamma G'$, where $(R, X')$ has the law $\mathsf{p}(\cdot \mid x, a)$, $A'$ the law
$\pi(\cdot \mid X')$ and $G'$ the law $\eta(X', A')$. Let $\gamma > 0$; the Cramér distance between
Borel probability measures $\nu, \nu'$ on $\mathbb{R}$ with distribution functions $F_\nu, F_{\nu'}$
is $\ell_2(\nu, \nu') = (\int_{\mathbb{R}} (F_\nu(t) - F_{\nu'}(t))^2 \, dt)^{1/2}$ in
$[0, \infty]$, and the supremum Cramér metric is
$\bar\ell_2(\eta, \mu) = \sup_{(x, a)} \ell_2(\eta(x, a), \mu(x, a))$. For all return-distribution
functions $\eta, \mu$ and every pair $(x, a)$, the squared Cramér distance
$\ell_2^2((\mathcal{T}^\pi \eta)(x, a), (\mathcal{T}^\pi \mu)(x, a))$ is at most $\gamma$ times the
square $\bar\ell_2^2(\eta, \mu)$ of the supremum Cramér distance, in $[0, \infty]$.**

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018. -/
theorem cramerDistance_sq_distBellman_le [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) {γ : ℝ} (hγ : 0 < γ)
    (η μ : ReturnDistribution X A) (x : X) (a : A) :
    cramerDistance (distBellman κ π γ η x a) (distBellman κ π γ μ x a) ^ 2 ≤
      ENNReal.ofReal γ * supCramerDistance η μ ^ 2 := by
  set w : X × A → ℝ := fun p ↦ (pairWeight κ π x a p : ℝ) with hw
  set ρ : X × A → Measure ℝ := fun p ↦ (nextRewardLaw κ x a p.1 : Measure ℝ) with hρ
  set Δ : X × A → ℝ → ℝ := fun p s ↦
    cdf (η p.1 p.2 : Measure ℝ) s - cdf (μ p.1 p.2 : Measure ℝ) s with hΔ
  have hΔm : ∀ p, Measurable (Δ p) := fun p ↦
    (cdf (η p.1 p.2 : Measure ℝ)).mono.measurable.sub (cdf (μ p.1 p.2 : Measure ℝ)).mono.measurable
  have hΔb : ∀ p s, |Δ p s| ≤ 1 := fun p s ↦ abs_cdf_sub_le _ _ s
  have hcomp : ∀ p t, Measurable fun r ↦ Δ p ((t - r) / γ) := fun p t ↦
    (hΔm p).comp ((measurable_const.sub measurable_id).div_const γ)
  have hint : ∀ p t (ν : ProbabilityMeasure ℝ), Integrable
      (fun r ↦ cdf (ν : Measure ℝ) ((t - r) / γ)) (ρ p) := fun p t ν ↦
    Integrable.of_bound (measurable_cdf_comp _ t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  -- the difference of the distribution functions of the images
  have hD : ∀ t, cdf (distBellman κ π γ η x a : Measure ℝ) t -
      cdf (distBellman κ π γ μ x a : Measure ℝ) t = ∑ p, w p * ∫ r, Δ p ((t - r) / γ) ∂(ρ p) := by
    intro t
    rw [cdf_distBellman κ π hγ, cdf_distBellman κ π hγ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_sub, ← integral_sub (hint p t _) (hint p t _)]
  -- pointwise bound by Jensen's inequality, twice
  have hpt : ∀ t, ENNReal.ofReal ((cdf (distBellman κ π γ η x a : Measure ℝ) t -
      cdf (distBellman κ π γ μ x a : Measure ℝ) t) ^ 2) ≤
      ∑ p, (pairWeight κ π x a p : ℝ≥0∞) *
        ∫⁻ r, ENNReal.ofReal (Δ p ((t - r) / γ) ^ 2) ∂(ρ p) := by
    intro t
    have hw0 : ∀ p ∈ Finset.univ, 0 ≤ w p := fun p _ ↦ (pairWeight κ π x a p).2
    have hw1 : ∑ p ∈ Finset.univ, w p = 1 := sum_pairWeight_real κ π x a
    have hJ := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le hw0 hw1
      (p := fun p ↦ ∫ r, Δ p ((t - r) / γ) ∂(ρ p)) fun p _ ↦ Set.mem_univ _
    simp only [smul_eq_mul] at hJ
    have hsq : ∀ p, (∫ r, Δ p ((t - r) / γ) ∂(ρ p)) ^ 2 ≤ ∫ r, Δ p ((t - r) / γ) ^ 2 ∂(ρ p) :=
      fun p ↦ sq_integral_le (hcomp p t) fun r ↦ hΔb p _
    rw [hD]
    calc ENNReal.ofReal ((∑ p, w p * ∫ r, Δ p ((t - r) / γ) ∂(ρ p)) ^ 2)
        ≤ ENNReal.ofReal (∑ p, w p * ∫ r, Δ p ((t - r) / γ) ^ 2 ∂(ρ p)) := by
          refine ENNReal.ofReal_le_ofReal (hJ.trans (Finset.sum_le_sum fun p _ ↦ ?_))
          exact mul_le_mul_of_nonneg_left (hsq p) (hw0 p (Finset.mem_univ _))
      _ = ∑ p, (pairWeight κ π x a p : ℝ≥0∞) *
            ∫⁻ r, ENNReal.ofReal (Δ p ((t - r) / γ) ^ 2) ∂(ρ p) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ mul_nonneg (hw0 p (Finset.mem_univ _))
            (integral_nonneg fun r ↦ sq_nonneg _)]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [ENNReal.ofReal_mul (hw0 p (Finset.mem_univ _)), ENNReal.ofReal_coe_nnreal,
            ofReal_integral_eq_lintegral_ofReal]
          · exact Integrable.of_bound ((hcomp p t).pow_const 2).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun r ↦ by
                rw [Real.norm_eq_abs, abs_pow]
                nlinarith [hΔb p ((t - r) / γ), abs_nonneg (Δ p ((t - r) / γ))])
          · exact Filter.Eventually.of_forall fun r ↦ sq_nonneg _
  -- integrate in `t`, exchange the integrals and change variables
  have hf : ∀ p, Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (Δ p ((q.1 - q.2) / γ) ^ 2) := fun p ↦
    (((hΔm p).comp ((measurable_fst.sub measurable_snd).div_const γ)).pow_const 2).ennreal_ofReal
  have hS : ∀ p : X × A, cramerDistance (η p.1 p.2) (μ p.1 p.2) ≤ supCramerDistance η μ :=
    fun p ↦ le_iSup₂ (f := fun x a ↦ cramerDistance (η x a) (μ x a)) p.1 p.2
  rw [cramerDistance_sq]
  calc ∫⁻ t, ENNReal.ofReal ((cdf (distBellman κ π γ η x a : Measure ℝ) t -
        cdf (distBellman κ π γ μ x a : Measure ℝ) t) ^ 2)
      ≤ ∫⁻ t, ∑ p, (pairWeight κ π x a p : ℝ≥0∞) *
          ∫⁻ r, ENNReal.ofReal (Δ p ((t - r) / γ) ^ 2) ∂(ρ p) := lintegral_mono hpt
    _ = ∑ p, (pairWeight κ π x a p : ℝ≥0∞) *
          ∫⁻ t, ∫⁻ r, ENNReal.ofReal (Δ p ((t - r) / γ) ^ 2) ∂(ρ p) := by
        rw [lintegral_finsetSum' _ fun p _ ↦
          ((hf p).lintegral_prod_right').const_mul _ |>.aemeasurable]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ = ∑ p, (pairWeight κ π x a p : ℝ≥0∞) *
          (ENNReal.ofReal γ * cramerDistance (η p.1 p.2) (μ p.1 p.2) ^ 2) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [lintegral_lintegral_swap (f := fun t r ↦ ENNReal.ofReal (Δ p ((t - r) / γ) ^ 2))
          (hf p).aemeasurable]
        simp_rw [lintegral_comp_affine (fun s ↦ ENNReal.ofReal (Δ p s ^ 2)) hγ]
        rw [lintegral_const, measure_univ, mul_one, cramerDistance_sq]
    _ ≤ ∑ p, (pairWeight κ π x a p : ℝ≥0∞) * (ENNReal.ofReal γ * supCramerDistance η μ ^ 2) := by
        gcongr with p
        exact hS p
    _ = ENNReal.ofReal γ * supCramerDistance η μ ^ 2 := by
        rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, sum_pairWeight, ENNReal.coe_one,
          one_mul]

-- With discount `0`, the operator does not depend on its argument.
private lemma distBellman_zero [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) (η μ : ReturnDistribution X A) :
    distBellman κ π 0 η = distBellman κ π 0 μ := by
  have h : ∀ ν : ProbabilityMeasure ℝ,
      ν.map (fun t ↦ (0 : ℝ) * t) = ⟨Measure.dirac 0, inferInstance⟩ :=
    fun ν ↦ by
      ext1
      simp only [ProbabilityMeasure.toMeasure_map, zero_mul, Measure.map_const, measure_univ,
        one_smul]
      rfl
  funext x a
  simp only [distBellman, h]

/-- **Let $\mathcal{X}$ and $\mathcal{A}$ be finite sets of states and actions, $\mathcal{X}$ a
measurable space with measurable singletons, $\mathsf{p}$ a reward–transition kernel (for each pair
$(x, a)$ a joint law $\mathsf{p}(\cdot \mid x, a)$ of the reward and the next state, with transition
probabilities $P(x' \mid x, a)$) and $\pi$ a stochastic policy; the distributional Bellman operator
$\mathcal{T}^\pi$ with discount $\gamma$ sends a return-distribution function $\eta$, a family of
Borel probability measures on $\mathbb{R}$ indexed by the pairs, to the family of laws of
$R + \gamma G'$, where $(R, X')$ has the law $\mathsf{p}(\cdot \mid x, a)$, $A'$ the law
$\pi(\cdot \mid X')$ and $G'$ the law $\eta(X', A')$. Let $\gamma \ge 0$; the Cramér distance
between Borel probability measures $\nu, \nu'$ on $\mathbb{R}$ with distribution functions
$F_\nu, F_{\nu'}$ is
$\ell_2(\nu, \nu') = (\int_{\mathbb{R}} (F_\nu(t) - F_{\nu'}(t))^2 \, dt)^{1/2}$ in $[0, \infty]$,
and the supremum Cramér metric is
$\bar\ell_2(\eta, \mu) = \sup_{(x, a)} \ell_2(\eta(x, a), \mu(x, a))$. Then $\mathcal{T}^\pi$ is
$\sqrt{\gamma}$-Lipschitz for $\bar\ell_2$: for all return-distribution functions $\eta, \mu$,
$\bar\ell_2(\mathcal{T}^\pi \eta, \mathcal{T}^\pi \mu) \le \sqrt{\gamma} \, \bar\ell_2(\eta, \mu)$
in $[0, \infty]$, with $0 \cdot \infty = 0$.**

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018. -/
theorem supCramerDistance_distBellman_le [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) {γ : ℝ} (hγ : 0 ≤ γ)
    (η μ : ReturnDistribution X A) :
    supCramerDistance (distBellman κ π γ η) (distBellman κ π γ μ) ≤
      ENNReal.ofReal (√γ) * supCramerDistance η μ := by
  rcases hγ.eq_or_lt with h0 | hpos
  · subst h0
    rw [distBellman_zero κ π η μ, supCramerDistance_self]
    exact zero_le
  refine iSup₂_le fun x a ↦ ?_
  have hsq := cramerDistance_sq_distBellman_le κ π hpos η μ x a
  have e : ENNReal.ofReal γ * supCramerDistance η μ ^ 2 =
      (ENNReal.ofReal (√γ) * supCramerDistance η μ) ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hγ]
  rw [e] at hsq
  have := ENNReal.rpow_le_rpow hsq (z := ((2 : ℕ) : ℝ)⁻¹) (by positivity)
  rwa [ENNReal.pow_rpow_inv_natCast two_ne_zero, ENNReal.pow_rpow_inv_natCast two_ne_zero] at this

end Cslib.Algorithms.Lean.MarkovDecision.DistributionalBellmanCramer
