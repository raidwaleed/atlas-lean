/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.BayesianDecisionModel
public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingRegretBounds
import Mathlib.Tactic

/-!
# Regret, ratio bounds and identities of Thompson sampling in the finite Bayesian decision model

In the finite Bayesian decision model of `BayesianDecisionModel`, Thompson sampling with
randomizations independent of the model and of all outcomes satisfies:

* `IsBayesianDecisionModel.integral_sum_regret_le`: if $\Gamma_t \le \Gamma$ almost surely for
  every round $t < T$, its Bayesian regret is at most $\sqrt{\Gamma T H(A^*)}$;
* `IsBayesianDecisionModel.integral_sum_regret_le_card`,
  `IsBayesianDecisionModel.integral_sum_regret_le_dim`,
  `IsBayesianDecisionModel.integral_sum_regret_le_fullInfo`: the bounds
  $\sqrt{K T H(A^*)/2}$, $\sqrt{d T H(A^*)/2}$ and $\sqrt{T H(A^*)/2}$ for $K$ actions, for mean
  rewards linear in features in $\mathbb R^d$ and for full information;
* `IsBayesianDecisionModel.posteriorInfoRatio_le_card_div_two`,
  `IsBayesianDecisionModel.posteriorInfoRatio_le_dim_div_two`,
  `IsBayesianDecisionModel.posteriorInfoRatio_le_half_of_fullInfo`: $\Gamma_t \le K/2$,
  $\Gamma_t \le d/2$ for linear mean rewards and $\Gamma_t \le 1/2$ for full information;
* `IsBayesianDecisionModel.posterior_identities`: the regret identity and the two information
  identities of a round, with sums over the actions of positive posterior probability, and the
  finiteness of the divergences and of the posterior mutual informations in them.

**Reading.** Each statement is the general theorem of `ThompsonSamplingRegretBounds`,
`LinearBanditInformationRatio`, `PosteriorLaws` or `ProbabilityMatchingIdentities` with the
hypotheses that the model supplies: the measurability of the optimal action, the bounded reward and,
for linear mean rewards, the conditional means of `IsBayesianDecisionModel.isLinearMeanModel`.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), §5, Proposition 1, pp. 12–13; §6.1, Proposition 2,
  pp. 14–15; §§6.3–6.5, Propositions 3–5, pp. 16–19.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Finset
  CSLibExt.MachineLearning.OnlineToBatch
open scoped ENNReal

namespace Cslib.MachineLearning.PosteriorInformationRatio

namespace IsBayesianDecisionModel

variable {Ω 𝔐 𝒜 𝒴 𝒰 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝔐] [MeasurableSpace 𝒜]
  [MeasurableSpace 𝒴] [MeasurableSpace 𝒰]
  [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜] [MeasurableSingletonClass 𝒜]
  {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel 𝔐 (𝒜 → 𝒴)} [IsMarkovKernel κ]
  {R : 𝒴 → ℝ} {pstar : Ω → 𝔐} {Astar : Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰}
  [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered set
of actions with measurable singletons, a nonempty standard Borel space of outcomes, a measurable
space of randomizations and a Markov kernel from models to outcome vectors, in the finite Bayesian
decision model with Thompson sampling and features $x_a \in \mathbb R^d$ of the actions such that
for every model $p$ some $\theta_p \in \mathbb R^d$ gives
$\int R(y_a) \, d\kappa(p)(y) = \langle x_a, \theta_p \rangle$ for every action $a$: almost surely
$\Gamma_t \le d/2$ in every round $t$, where $\Gamma_t = \delta_t^2 / g_t$ is the posterior
information ratio of round $t$, with $\delta_t$ the posterior expected reward gap and $g_t$ the
posterior information gain about the optimal action, with the value $0$ when $g_t \le 0$ and
$\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and $\delta_t \ne 0$.** Here $p^*$ is the
model, $A^*$ the optimal action, $Y_t$ the outcome vector and $U_t$ the randomization of round $t$,
which form the finite Bayesian decision model with the reward $R$; Thompson sampling plays
$A_t = \varphi_t(H_t, U_t)$ with posterior probabilities
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$, where $H_t$ is the history before
round $t$ and $\mathcal F_t$ its $\sigma$-algebra. No measurable choice of $p \mapsto \theta_p$ is
needed.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §6.5, Proposition 5, pp. 18–19, in substance. -/
theorem posteriorInfoRatio_le_dim_div_two {A : ℕ → Ω → 𝒜}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} {d : ℕ}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) (x : 𝒜 → EuclideanSpace ℝ (Fin d))
    (hlin : ∀ p, ∃ θ : EuclideanSpace ℝ (Fin d), ∀ a, meanReward κ R p a = inner ℝ (x a) θ)
    (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (d / 2) := by
  obtain ⟨c, hc⟩ := hM.reward_mem
  exact hTS.posteriorInfoRatio_le_dim_div_two (hM.isLinearMeanModel hTS x hlin)
    hM.measurable_outcome hM.measurable_randomization hM.measurable_reward hc t

/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered set
of actions with measurable singletons, a nonempty standard Borel space of outcomes, a measurable
space of randomizations and a Markov kernel from models to outcome vectors, in the finite Bayesian
decision model with Thompson sampling: almost surely $\Gamma_t \le K/2$ in every round $t$, where
$K$ is the number of actions and $\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio of
round $t$, with $\delta_t$ the posterior expected reward gap and $g_t$ the posterior information
gain about the optimal action, with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and the value
$\infty$ when $g_t \le 0$ and $\delta_t \ne 0$.** Here $p^*$ is the model, $A^*$ the optimal action,
$Y_t$ the outcome vector and $U_t$ the randomization of round $t$, which form the finite Bayesian
decision model with the reward $R$; Thompson sampling plays $A_t = \varphi_t(H_t, U_t)$ with
posterior probabilities $P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$, where $H_t$
is the history before round $t$ and $\mathcal F_t$ its $\sigma$-algebra. Labeling the actions by the
standard basis vectors of $\mathbb R^K$ makes every mean reward linear, with the mean rewards of the
model as parameter.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §6.5, Proposition 5, pp. 18–19 and §6.3, Proposition 3, p.
16, in substance. -/
theorem posteriorInfoRatio_le_card_div_two {A : ℕ → Ω → 𝒜}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (Fintype.card 𝒜 / 2) := by
  refine hM.posteriorInfoRatio_le_dim_div_two hTS
    (fun a => EuclideanSpace.single (Fintype.equivFin 𝒜 a) 1) (fun p => ?_) t
  refine ⟨WithLp.toLp 2 fun j => meanReward κ R p ((Fintype.equivFin 𝒜).symm j), fun a => ?_⟩
  rw [EuclideanSpace.inner_single_left]
  simp

omit [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered set
of actions with measurable singletons, a measurable space of outcomes, a measurable space of
randomizations and a Markov kernel from models to outcome vectors, in the finite Bayesian decision
model with Thompson sampling and a real $\Gamma \ge 0$: if $\Gamma_t \le \Gamma$ almost surely for
every round $t < T$, where $\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio of round
$t$, with $\delta_t$ the posterior expected reward gap and $g_t$ the posterior information gain
about the optimal action, with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and the value
$\infty$ when $g_t \le 0$ and $\delta_t \ne 0$, then the Bayesian regret of the first $T$ rounds is
at most $\sqrt{\Gamma T H(A^*)}$, with $H(A^*)$ the entropy of the optimal action:**
$$E\Bigl[\sum_{t < T} \bigl(R(Y_{t,A^*}) - R(Y_{t,A_t})\bigr)\Bigr] \le \sqrt{\Gamma T H(A^*)}.$$
Here $p^*$ is the model, $A^*$ the optimal action, $Y_t$ the outcome vector and $U_t$ the
randomization of round $t$, which form the finite Bayesian decision model with the reward $R$;
Thompson sampling plays $A_t = \varphi_t(H_t, U_t)$ with posterior probabilities
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$, where $H_t$ is the history before
round $t$ and $\mathcal F_t$ its $\sigma$-algebra.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §5, Proposition 1, pp. 12–13, in substance. -/
theorem integral_sum_regret_le {A : ℕ → Ω → 𝒜} {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) {Γ : ℝ} (hΓ0 : 0 ≤ Γ) {T : ℕ}
    (hΓ : ∀ t < T, ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal Γ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
      √(Γ * T * optimalEntropy P Astar) := by
  obtain ⟨c, hc⟩ := hM.reward_mem
  exact hTS.integral_sum_regret_le hM.measurable_optimal hM.measurable_outcome
    hM.measurable_randomization hM.measurable_reward hc hΓ0 hΓ

/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered set
of actions with measurable singletons, a nonempty standard Borel space of outcomes, a measurable
space of randomizations and a Markov kernel from models to outcome vectors, in the finite Bayesian
decision model, Thompson sampling with $K$ actions has Bayesian regret over the first $T$ rounds at
most $\sqrt{K T H(A^*)/2}$ and at most $\sqrt{K T \log K/2}$, with $H(A^*)$ the entropy of the
optimal action.** Here $p^*$ is the model, $A^*$ the optimal action, $Y_t$ the outcome vector and
$U_t$ the randomization of round $t$, which form the finite Bayesian decision model with the reward
$R$; Thompson sampling plays $A_t = \varphi_t(H_t, U_t)$ with posterior probabilities
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$, where $H_t$ is the history before
round $t$ and $\mathcal F_t$ its $\sigma$-algebra.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §6.3, Proposition 3, p. 16, in substance. -/
theorem integral_sum_regret_le_card {A : ℕ → Ω → 𝒜} {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
        √(Fintype.card 𝒜 * T * optimalEntropy P Astar / 2) ∧
      ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
        √(Fintype.card 𝒜 * T * Real.log (Fintype.card 𝒜) / 2) := by
  obtain ⟨c, hc⟩ := hM.reward_mem
  exact hTS.integral_sum_regret_le_card hM.measurable_optimal hM.measurable_outcome
    hM.measurable_randomization hM.measurable_reward hc T

/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered set
of actions with measurable singletons, a nonempty standard Borel space of outcomes, a measurable
space of randomizations and a Markov kernel from models to outcome vectors, in the finite Bayesian
decision model with Thompson sampling and features $x_a \in \mathbb R^d$ of the actions such that
for every model $p$ some $\theta_p \in \mathbb R^d$ gives
$\int R(y_a) \, d\kappa(p)(y) = \langle x_a, \theta_p \rangle$ for every action $a$: the Bayesian
regret over the first $T$ rounds is at most $\sqrt{d T H(A^*)/2}$ and at most $\sqrt{d T \log K/2}$,
with $H(A^*)$ the entropy of the optimal action and $K$ the number of actions.** Here $p^*$ is the
model, $A^*$ the optimal action, $Y_t$ the outcome vector and $U_t$ the randomization of round $t$,
which form the finite Bayesian decision model with the reward $R$; Thompson sampling plays
$A_t = \varphi_t(H_t, U_t)$ with posterior probabilities
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$, where $H_t$ is the history before
round $t$ and $\mathcal F_t$ its $\sigma$-algebra. No measurable choice of $p \mapsto \theta_p$ is
needed.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §6.5, Proposition 5, pp. 18–19, in substance. -/
theorem integral_sum_regret_le_dim {A : ℕ → Ω → 𝒜} {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜}
    {d : ℕ} (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) (x : 𝒜 → EuclideanSpace ℝ (Fin d))
    (hlin : ∀ p, ∃ θ : EuclideanSpace ℝ (Fin d), ∀ a, meanReward κ R p a = inner ℝ (x a) θ)
    (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
        √(d * T * optimalEntropy P Astar / 2) ∧
      ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
        √(d * T * Real.log (Fintype.card 𝒜) / 2) := by
  obtain ⟨c, hc⟩ := hM.reward_mem
  exact hTS.integral_sum_regret_le_dim (hM.isLinearMeanModel hTS x hlin) hM.measurable_outcome
    hM.measurable_randomization hM.measurable_reward hc T

/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered set
of actions with measurable singletons, a nonempty standard Borel space of outcomes, a measurable
space of randomizations and a Markov kernel from models to outcome vectors, in the finite Bayesian
decision model with Thompson sampling, almost surely in every round $t$, with $\alpha_a$ the
posterior probability that the optimal action is $a$ and $S$ the set of actions with $\alpha_a > 0$:
the posterior expected reward gap is $\delta_t = \sum_{a \in S} \alpha_a \Delta_{aa}$, and the
posterior information gain is $g_t = \sum_{a \in S} \alpha_a I_t(A^*; Y_{t,a})$ and
$g_t = \sum_{a, b \in S} \alpha_a \alpha_b D(Q_{a \mid b} \,\|\, Q_a)$, where every divergence
$D(Q_{a \mid b} \,\|\, Q_a)$ and every posterior mutual information $I_t(A^*; Y_{t,a})$ with
$a, b \in S$ is finite.** Here $Q_a$ is the posterior law of $Y_{t,a}$, $Q_{a \mid b}$ its posterior
law given $A^* = b$, $\Delta_{ab}$ the mean of the reward under $Q_{a \mid b}$ minus its mean under
$Q_a$, $I_t$ the posterior mutual information and $D$ the relative entropy. Here $p^*$ is the model,
$A^*$ the optimal action, $Y_t$ the outcome vector and $U_t$ the randomization of round $t$, which
form the finite Bayesian decision model with the reward $R$; Thompson sampling plays
$A_t = \varphi_t(H_t, U_t)$ with posterior probabilities
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$, where $H_t$ is the history before
round $t$ and $\mathcal F_t$ its $\sigma$-algebra.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §6.1, Proposition 2, pp. 14–15, in substance. -/
theorem posterior_identities {A : ℕ → Ω → 𝒜} {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) (t : ℕ) :
    ∀ᵐ ω ∂P,
      posteriorGap P Astar A Y R t ω =
        ∑ a ∈ Finset.univ.filter (fun a => 0 < posteriorProb P Astar A Y t (history A Y t ω) a),
          posteriorProb P Astar A Y t (history A Y t ω) a *
            posteriorMeanShift P Astar A Y t R (history A Y t ω) a a ∧
      posteriorInfoGain P Astar A Y t ω =
        ∑ a ∈ Finset.univ.filter (fun a => 0 < posteriorProb P Astar A Y t (history A Y t ω) a),
          posteriorProb P Astar A Y t (history A Y t ω) a *
            (posteriorMutualInfo P Astar A Y t (history A Y t ω) a).toReal ∧
      posteriorInfoGain P Astar A Y t ω =
        ∑ a ∈ Finset.univ.filter (fun a => 0 < posteriorProb P Astar A Y t (history A Y t ω) a),
          ∑ b ∈ Finset.univ.filter (fun b => 0 < posteriorProb P Astar A Y t (history A Y t ω) b),
            posteriorProb P Astar A Y t (history A Y t ω) a *
              posteriorProb P Astar A Y t (history A Y t ω) b *
                (klDiv (posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) a b)
                  (posteriorOutcomeLaw P Astar A Y t (history A Y t ω) a)).toReal ∧
      (∀ a b, 0 < posteriorProb P Astar A Y t (history A Y t ω) a →
        0 < posteriorProb P Astar A Y t (history A Y t ω) b →
        klDiv (posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) a b)
          (posteriorOutcomeLaw P Astar A Y t (history A Y t ω) a) ≠ ∞) ∧
      (∀ a, 0 < posteriorProb P Astar A Y t (history A Y t ω) a →
        posteriorMutualInfo P Astar A Y t (history A Y t ω) a ≠ ∞) := by
  obtain ⟨c, hc⟩ := hM.reward_mem
  filter_upwards [posteriorGap_ae_eq_sum hM.measurable_optimal
      (hTS.1.measurable_action hM.measurable_outcome hM.measurable_randomization)
      hM.measurable_outcome (hTS.isPosteriorSampling hM.measurable_optimal hM.measurable_outcome
        hM.measurable_randomization t) hM.measurable_reward
      (C := |c| + 1) (fun y => abs_le.2 ⟨by linarith [(hc y).1, neg_abs_le c],
        by linarith [(hc y).2, le_abs_self c]⟩),
    hTS.posteriorInfoGain_ae_eq_sum_posteriorMutualInfo hM.measurable_optimal
      hM.measurable_outcome hM.measurable_randomization t] with ω h1 h2
  refine ⟨h1, h2.1, h2.2, fun a b _ hb => klDiv_posteriorCondOutcomeLaw_ne_top P Astar A Y t _ a hb,
    fun a _ => ?_⟩
  rw [posteriorMutualInfo_eq_sum]
  exact ENNReal.sum_ne_top.2 fun b hb => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (klDiv_posteriorCondOutcomeLaw_ne_top P Astar A Y t _ a (Finset.mem_filter.1 hb).2)

end IsBayesianDecisionModel

/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered set
of actions with measurable singletons, a nonempty standard Borel space of observations, a measurable
space of randomizations and a Markov kernel from models to outcome vectors, in the finite Bayesian
decision model with full information, $Y_{t,a} = (a, W_t)$ with an observation $W_t$ common to all
actions, Thompson sampling has $\Gamma_t \le 1/2$ almost surely in every round $t$, where
$\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio of round $t$, with $\delta_t$ the
posterior expected reward gap and $g_t$ the posterior information gain about the optimal action,
with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and
$\delta_t \ne 0$.** Here $p^*$ is the model, $A^*$ the optimal action, $Y_t$ the outcome vector and
$U_t$ the randomization of round $t$, which form the finite Bayesian decision model with the reward
$R$; Thompson sampling plays $A_t = \varphi_t(H_t, U_t)$ with posterior probabilities
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$, where $H_t$ is the history before
round $t$ and $\mathcal F_t$ its $\sigma$-algebra.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §§6.3–6.5, Propositions 3–5, pp. 16–19, in substance. -/
theorem IsBayesianDecisionModel.posteriorInfoRatio_le_half_of_fullInfo {Ω 𝔐 𝒜 𝒲 𝒰 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝔐] [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒰] [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜] [MeasurableSingletonClass 𝒜]
    [StandardBorelSpace 𝒲] [Nonempty 𝒲] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel 𝔐 (𝒜 → 𝒜 × 𝒲)} [IsMarkovKernel κ] {R : 𝒜 × 𝒲 → ℝ} {pstar : Ω → 𝔐}
    {Astar : Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒜 × 𝒲} {U : ℕ → Ω → 𝒰} {A : ℕ → Ω → 𝒜}
    {φ : (t : ℕ) → (Fin t → 𝒜 × (𝒜 × 𝒲)) × 𝒰 → 𝒜}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) {W : ℕ → Ω → 𝒲}
    (hfull : ∀ s ω a, Y s ω a = (a, W s ω)) (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (1 / 2) := by
  obtain ⟨c, hc⟩ := hM.reward_mem
  exact Cslib.MachineLearning.PosteriorInformationRatio.posteriorInfoRatio_le_half_of_fullInfo
    hM.measurable_optimal
    (hTS.1.measurable_action hM.measurable_outcome hM.measurable_randomization)
    hM.measurable_outcome (hTS.isPosteriorSampling hM.measurable_optimal hM.measurable_outcome
      hM.measurable_randomization t) hfull hM.measurable_reward hc

/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered set
of actions with measurable singletons, a nonempty standard Borel space of observations, a measurable
space of randomizations and a Markov kernel from models to outcome vectors, in the finite Bayesian
decision model with full information, $Y_{t,a} = (a, W_t)$ with an observation $W_t$ common to all
actions, Thompson sampling has Bayesian regret over the first $T$ rounds at most
$\sqrt{T H(A^*)/2}$, with $H(A^*)$ the entropy of the optimal action.** Here $p^*$ is the model,
$A^*$ the optimal action, $Y_t$ the outcome vector and $U_t$ the randomization of round $t$, which
form the finite Bayesian decision model with the reward $R$; Thompson sampling plays
$A_t = \varphi_t(H_t, U_t)$ with posterior probabilities
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$, where $H_t$ is the history before
round $t$ and $\mathcal F_t$ its $\sigma$-algebra.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §§6.3–6.5, Propositions 3–5, pp. 16–19, in substance. -/
theorem IsBayesianDecisionModel.integral_sum_regret_le_fullInfo {Ω 𝔐 𝒜 𝒲 𝒰 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝔐] [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒰] [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜] [MeasurableSingletonClass 𝒜]
    [StandardBorelSpace 𝒲] [Nonempty 𝒲] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Kernel 𝔐 (𝒜 → 𝒜 × 𝒲)} [IsMarkovKernel κ] {R : 𝒜 × 𝒲 → ℝ} {pstar : Ω → 𝔐}
    {Astar : Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒜 × 𝒲} {U : ℕ → Ω → 𝒰} {A : ℕ → Ω → 𝒜}
    {φ : (t : ℕ) → (Fin t → 𝒜 × (𝒜 × 𝒲)) × 𝒰 → 𝒜}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) {W : ℕ → Ω → 𝒲}
    (hfull : ∀ s ω a, Y s ω a = (a, W s ω)) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
      √(T * optimalEntropy P Astar / 2) := by
  obtain ⟨c, hc⟩ := hM.reward_mem
  exact hTS.integral_sum_regret_le_fullInfo hM.measurable_optimal hM.measurable_outcome
    hM.measurable_randomization hfull hM.measurable_reward hc T

end Cslib.MachineLearning.PosteriorInformationRatio
