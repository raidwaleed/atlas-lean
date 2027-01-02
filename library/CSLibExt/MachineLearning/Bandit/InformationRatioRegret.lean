/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.OptimalActionEntropyBudget
public import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Regret bound through the information ratio

A bound on the information ratio turns into a bound on the Bayesian regret. On a probability space,
let $\mathcal A$ be a finite set of actions with measurable singletons and $\mathcal Y$ a measurable
space of outcomes, let the optimal action $A^*$, the actions $A_t$ and the outcome vectors $Y_t$ be
measurable, and let $R$ be a measurable reward with $|R| \le C$. Write $\delta_t$ for the posterior
expected reward gap of round $t$, $g_t$ for the posterior information gain about $A^*$,
$\Gamma_t = \delta_t^2 / g_t$ for the information ratio, with the value $0$ when $g_t \le 0$ and
$\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and $\delta_t \ne 0$, and $H(A^*)$ for the
entropy of the law of $A^*$. If $\Gamma_t \le \Gamma$ almost surely for every round $t < T$, for a
real number $\Gamma \ge 0$, then for every policy

$$\mathbb{E}\Bigl[\sum_{t < T} \bigl(R(Y_{t, A^*}) - R(Y_{t, A_t})\bigr)\Bigr] \le
  \sqrt{\Gamma\, T\, H(A^*)} \le \sqrt{\Gamma\, T \log |\mathcal A|}.$$

**Setting.** Optimal action, actions, outcomes, histories, posterior expected reward gaps
$\delta_t$, posterior information gains $g_t$ about $A^*$ and information ratios
$\Gamma_t = \delta_t^2 / g_t$ are those of `PosteriorInformationRatio`, the entropy $H(A^*)$ that of
`OptimalActionEntropyBudget`, with rounds numbered from $0$. Nothing is assumed about how the
actions are chosen: the bound holds for every policy whose information ratios are bounded, Thompson
sampling included. The expectation averages over everything random: the prior, the outcomes and the
randomization of the policy.

* `optimalEntropy_le_log_card`: the entropy of the optimal action is at most $\log |\mathcal A|$.
* `integral_regret_eq_integral_posteriorGap`: the mean regret of a round is the mean posterior
  expected reward gap.
* `integral_sum_regret_le`, `integral_sum_regret_le_log_card`: the regret bound.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), Section 5, Proposition 1 and its proof, in substance.
-/

@[expose] public section

open MeasureTheory Real Filter CSLibExt.MachineLearning.OnlineToBatch
open scoped ENNReal

namespace Cslib.MachineLearning.PosteriorInformationRatio

variable {Ω 𝒜 𝒴 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]

/-- **For a probability measure, a finite set of actions $\mathcal A$ with measurable singletons and
a measurable optimal action $A^*$, the entropy $H(A^*)$ of the law of $A^*$ is at most
$\log |\mathcal A|$.**

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 5, in substance. -/
theorem optimalEntropy_le_log_card [MeasurableSpace Ω] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {Astar : Ω → 𝒜} (hAstar : Measurable Astar) :
    optimalEntropy P Astar ≤ log (Fintype.card 𝒜) := by
  have h := MathlibExt.Dynamics.KolmogorovSinaiWanted.sum_negMulLog_le_log_card Finset.univ
    (fun a => P.real (Astar ⁻¹' {a})) (fun a _ => measureReal_nonneg)
  have hs : ∑ a, P.real (Astar ⁻¹' {a}) = 1 := by
    rw [sum_measureReal_preimage_singleton _ fun a _ => hAstar (measurableSet_singleton a)]
    simp
  rw [hs, negMulLog_one, zero_add, one_mul, Finset.card_univ] at h
  exact h

variable [mΩ : MeasurableSpace Ω] [MeasurableSingletonClass 𝒜] {P : Measure Ω}
  [IsProbabilityMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {R : 𝒴 → ℝ}

omit [Fintype 𝒜] in
-- The regret of a round is integrable for a bounded measurable reward.
private lemma integrable_regret [Countable 𝒜] (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s)) (hR : Measurable R) {C : ℝ}
    (hRC : ∀ y, |R y| ≤ C) (t : ℕ) :
    Integrable (fun ω => R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) P := by
  have h1 : Measurable fun ω => Y t ω (Astar ω) := by
    have h : Measurable fun p : (𝒜 → 𝒴) × 𝒜 => p.1 p.2 :=
      measurable_from_prod_countable_left fun a => measurable_pi_apply a |>.comp measurable_id
    exact h.comp ((hY t).prodMk hAstar)
  have h2 : Measurable fun ω => Y t ω (A t ω) := by
    have h : Measurable fun p : (𝒜 → 𝒴) × 𝒜 => p.1 p.2 :=
      measurable_from_prod_countable_left fun a => measurable_pi_apply a |>.comp measurable_id
    exact h.comp ((hY t).prodMk (hA t))
  refine Integrable.of_bound (C := 2 * C) ((hR.comp h1).sub (hR.comp h2)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  calc |R (Y t ω (Astar ω)) - R (Y t ω (A t ω))|
      ≤ |R (Y t ω (Astar ω))| + |R (Y t ω (A t ω))| := abs_sub _ _
    _ ≤ 2 * C := by linarith [hRC (Y t ω (Astar ω)), hRC (Y t ω (A t ω))]

omit [Fintype 𝒜] in /-- **For a probability measure, a countable action set with measurable
singletons, measurable action and outcome maps and arbitrary maps $A^*$ and $R$, the mean regret of
a round equals the mean posterior expected reward gap.** Let $(\Omega,P)$ be a probability space,
$\mathcal A$ a countable set of actions with measurable singletons, $\mathcal Y$ a measurable
outcome space, $A^*: \Omega\to\mathcal A$ and $R:\mathcal Y\to\mathbb R$ arbitrary maps, and
$A_s:\Omega\to\mathcal A$ and $Y_s:\Omega\to\mathcal Y^{\mathcal A}$ measurable for every round $s$.
Write $Z_s=(A_s,Y_{s,A_s})$, $\mathcal F_t$ for the sigma-algebra generated by $Z_0,\dots,Z_{t-1}$
and $\delta_t=\mathbb E[R(Y_{t,A^*})-R(Y_{t,A_t})\mid\mathcal F_t]$. Then
$\mathbb E[R(Y_{t,A^*})-R(Y_{t,A_t})]=\mathbb E[\delta_t]$. Both sides use real Bochner integrals
and are zero if the regret function is not integrable. No measurability of $A^*$ or $R$ is required
for this totalized equality.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), proof of Proposition 1, in substance. -/
theorem integral_regret_eq_integral_posteriorGap [Countable 𝒜] (hA : ∀ s, Measurable (A s))
    (hY : ∀ s, Measurable (Y s)) (R : 𝒴 → ℝ) (t : ℕ) :
    ∫ ω, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P =
      ∫ ω, posteriorGap P Astar A Y R t ω ∂P := by
  rw [posteriorGap, integral_condExp (pastSigma_le (measurable_obs hA hY) t)]

-- For a ratio bounded by `Γ`, the gap is at most the square root of `Γ` times the gain.
private lemma posteriorGap_le_sqrt (hAstar : Measurable Astar) (hA : ∀ s, Measurable (A s))
    (hY : ∀ s, Measurable (Y s)) {Γ : ℝ} (hΓ0 : 0 ≤ Γ) {t : ℕ}
    (hΓ : ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal Γ) :
    ∀ᵐ ω ∂P, posteriorGap P Astar A Y R t ω ≤ √(Γ * posteriorInfoGain P Astar A Y t ω) := by
  filter_upwards [hΓ, posteriorInfoGain_nonneg P hAstar hA hY t] with ω hω hg
  have hne : posteriorInfoRatio P Astar A Y R t ω ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hω
  have hsq := sq_posteriorGap_le P Astar A Y R t ω hne
  have hle : (posteriorInfoRatio P Astar A Y R t ω).toReal ≤ Γ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hω
    rwa [ENNReal.toReal_ofReal hΓ0] at this
  have hsq' : posteriorGap P Astar A Y R t ω ^ 2 ≤ Γ * posteriorInfoGain P Astar A Y t ω :=
    hsq.trans (mul_le_mul_of_nonneg_right hle hg)
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq')

/-- **Regret bound through the information ratio: for a probability space, a finite set of actions
with measurable singletons, a measurable space of outcomes, measurable optimal action $A^*$, actions
and outcomes, a measurable reward $R$ with $|R| \le C$, a real number $\Gamma \ge 0$ and a number of
rounds $T$ with $\Gamma_t \le \Gamma$ almost surely for every $t < T$, where $\Gamma_t$ is the
posterior information ratio of round $t$, the Bayesian regret of the first $T$ rounds is at most
$\sqrt{\Gamma\, T\, H(A^*)}$, with $H(A^*)$ the entropy of the law of $A^*$.** Let $(\Omega, P)$ be
a probability space, $\mathcal A$ a finite set of actions with measurable singletons, $\mathcal Y$ a
measurable space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal action and, for each round
$t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions, all measurable,
and let $R : \mathcal Y \to \mathbb{R}$ be a measurable reward with $|R| \le C$. Round $t$ observes
$Z_t = (A_t, Y_{t, A_t})$, $\mathcal F_t$ is the $\sigma$-algebra generated by
$Z_0, \dots, Z_{t-1}$, $\delta_t$ is the posterior expected reward gap, $g_t$ the information gain
and $\Gamma_t = \delta_t^2 / g_t$ the information ratio of round $t$, with the value $0$ when
$g_t \le 0$ and $\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and $\delta_t \ne 0$, and
$H(A^*)$ is the entropy of the prior law of $A^*$. Then

$$\mathbb{E}\Bigl[\sum_{t<T} (R(Y_{t,A^*}) - R(Y_{t,A_t}))\Bigr] \le \sqrt{\Gamma T H(A^*)},$$

for every policy whose information ratios are bounded in this way.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 5, Proposition 1, in substance. -/
theorem integral_sum_regret_le (hAstar : Measurable Astar) (hA : ∀ s, Measurable (A s))
    (hY : ∀ s, Measurable (Y s)) (hR : Measurable R) {C : ℝ} (hRC : ∀ y, |R y| ≤ C) {Γ : ℝ}
    (hΓ0 : 0 ≤ Γ) {T : ℕ}
    (hΓ : ∀ t < T, ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal Γ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
      √(Γ * T * optimalEntropy P Astar) := by
  have hF : ∀ t, pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t ≤ mΩ :=
    fun t => pastSigma_le (measurable_obs hA hY) t
  -- the gains are integrable and nonnegative
  have hgint : ∀ t, Integrable (posteriorInfoGain P Astar A Y t) P := fun t =>
    (integrable_entropy_posteriorOptimal hAstar hA hY t).sub integrable_condExp
  have hgnn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ posteriorInfoGain P Astar A Y t ω :=
    ae_all_iff.2 fun t => posteriorInfoGain_nonneg P hAstar hA hY t
  let G : Ω → ℝ := fun ω => ∑ t ∈ Finset.range T, posteriorInfoGain P Astar A Y t ω
  have hGint : Integrable G P := integrable_finsetSum _ fun t _ => hgint t
  have hGnn : ∀ᵐ ω ∂P, G ω ∈ Set.Ici (0 : ℝ) := by
    filter_upwards [hgnn] with ω hω
    exact Finset.sum_nonneg fun t _ => hω t
  -- the regret is the sum of the mean gaps
  rw [integral_finsetSum _ fun t _ => integrable_regret hAstar hA hY hR hRC t]
  simp only [integral_regret_eq_integral_posteriorGap hA hY R]
  have hδint : ∀ t, Integrable (posteriorGap P Astar A Y R t) P := fun t => integrable_condExp
  rw [← integral_finsetSum _ fun t _ => hδint t]
  -- pointwise, the sum of the gaps is at most the square root of `Γ T G`
  have hpt : ∀ᵐ ω ∂P, ∑ t ∈ Finset.range T, posteriorGap P Astar A Y R t ω ≤
      √(Γ * T * G ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range T, posteriorGap P Astar A Y R t ω ≤
        √(Γ * posteriorInfoGain P Astar A Y t ω) := by
      rw [ae_all_iff]
      intro t
      by_cases ht : t < T
      · filter_upwards [posteriorGap_le_sqrt hAstar hA hY hΓ0 (hΓ t ht)] with ω hω _ using hω
      · exact Eventually.of_forall fun ω h => absurd (Finset.mem_range.1 h) ht
    filter_upwards [hall, hgnn] with ω hω hg
    refine (Finset.sum_le_sum hω).trans ?_
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range T)
      (f := fun t => √(Γ * posteriorInfoGain P Astar A Y t ω))
    have hsq : ∀ t, √(Γ * posteriorInfoGain P Astar A Y t ω) ^ 2 =
        Γ * posteriorInfoGain P Astar A Y t ω := fun t =>
      Real.sq_sqrt (mul_nonneg hΓ0 (hg t))
    simp only [hsq, Finset.card_range, ← Finset.mul_sum] at hcs
    have hnn : 0 ≤ ∑ t ∈ Finset.range T, √(Γ * posteriorInfoGain P Astar A Y t ω) :=
      Finset.sum_nonneg fun t _ => Real.sqrt_nonneg _
    calc ∑ t ∈ Finset.range T, √(Γ * posteriorInfoGain P Astar A Y t ω)
        = √((∑ t ∈ Finset.range T, √(Γ * posteriorInfoGain P Astar A Y t ω)) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ √(Γ * T * G ω) := Real.sqrt_le_sqrt (by rw [mul_comm Γ, mul_assoc]; exact hcs)
  -- Jensen for the square root, then the entropy budget
  have hc : 0 ≤ Γ * T := mul_nonneg hΓ0 (Nat.cast_nonneg T)
  have hcG : ∀ᵐ ω ∂P, Γ * T * G ω ∈ Set.Ici (0 : ℝ) := by
    filter_upwards [hGnn] with ω hω
    exact mul_nonneg hc hω
  have hsqrtint : Integrable (fun ω => √(Γ * T * G ω)) P := by
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add
      (hGint.const_mul (Γ * T))).div_const 2)
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (hGint.const_mul (Γ * T)).aestronglyMeasurable) ?_
    filter_upwards [hcG] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := sq_nonneg (√(Γ * T * G ω) - 1)
    rw [sub_sq, Real.sq_sqrt hω] at h
    simp only [Pi.add_apply]
    linarith
  have hJ := Real.strictConcaveOn_sqrt.concaveOn.le_map_integral
    Real.continuous_sqrt.continuousOn isClosed_Ici hcG (hGint.const_mul (Γ * T)) hsqrtint
  have hbudget : ∫ ω, G ω ∂P ≤ optimalEntropy P Astar := by
    simp only [G]
    rw [integral_finsetSum _ fun t _ => hgint t]
    exact sum_integral_posteriorInfoGain_le hAstar hA hY T
  calc ∫ ω, ∑ t ∈ Finset.range T, posteriorGap P Astar A Y R t ω ∂P
      ≤ ∫ ω, √(Γ * T * G ω) ∂P :=
        integral_mono_ae (integrable_finsetSum _ fun t _ => hδint t) hsqrtint hpt
    _ ≤ √(∫ ω, Γ * T * G ω ∂P) := hJ
    _ ≤ √(Γ * T * optimalEntropy P Astar) := by
        rw [integral_const_mul]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbudget hc)

/-- **For a probability space, a finite set $\mathcal A$ of actions with measurable singletons, a
measurable space of outcomes, measurable optimal action, actions and outcomes, a measurable reward
$R$ with $|R| \le C$, a real number $\Gamma \ge 0$ and a number of rounds $T$ with
$\Gamma_t \le \Gamma$ almost surely for every $t < T$, where $\Gamma_t$ is the posterior information
ratio of round $t$, the Bayesian regret of the first $T$ rounds is at most
$\sqrt{\Gamma\, T \log |\mathcal A|}$.** Let $(\Omega, P)$ be a probability space, $\mathcal A$ a
finite set of actions with measurable singletons, $\mathcal Y$ a measurable space of outcomes,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played and $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions, all measurable, and let $R : \mathcal Y \to \mathbb{R}$ be a
measurable reward with $|R| \le C$. Round $t$ observes $Z_t = (A_t, Y_{t, A_t})$, $\mathcal F_t$ is
the $\sigma$-algebra generated by $Z_0, \dots, Z_{t-1}$, $\delta_t$ is the posterior expected reward
gap, $g_t$ the information gain and $\Gamma_t = \delta_t^2 / g_t$ the information ratio of round
$t$, with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and the value $\infty$ when $g_t \le 0$
and $\delta_t \ne 0$, and $H(A^*)$ is the entropy of the prior law of $A^*$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 5, Proposition 1, in substance. -/
theorem integral_sum_regret_le_log_card (hAstar : Measurable Astar) (hA : ∀ s, Measurable (A s))
    (hY : ∀ s, Measurable (Y s)) (hR : Measurable R) {C : ℝ} (hRC : ∀ y, |R y| ≤ C) {Γ : ℝ}
    (hΓ0 : 0 ≤ Γ) {T : ℕ}
    (hΓ : ∀ t < T, ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal Γ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
      √(Γ * T * log (Fintype.card 𝒜)) :=
  (integral_sum_regret_le hAstar hA hY hR hRC hΓ0 hΓ).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (optimalEntropy_le_log_card P hAstar)
      (mul_nonneg hΓ0 (Nat.cast_nonneg T))))

end Cslib.MachineLearning.PosteriorInformationRatio
