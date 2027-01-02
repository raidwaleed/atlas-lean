/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DecisionMaking.ConditionalRegret
public import CSLibExt.MachineLearning.DecisionMaking.EstimationToDecisions
import Mathlib.Tactic

/-!
# The regret of estimation to decisions

A learner that follows estimation to decisions plays, at each round, against its current estimate
of the model. Summing the bound of one round over the rounds turns the quality of the estimates
into a bound on the regret. The setting is a realizable problem: a class $\mathcal M$ of models
with mean rewards in $[0, 1]$ and optimal decisions, one of which, $M^\star$, generates the data.
The regret $\mathrm{Reg}_T$ of a run of $T$ rounds is a function of its history
(`RealizableProblem.conditionalRegret`).

* `decRef_le_one`: the coefficient $\mathrm{dec}_\gamma(\mathcal M, \bar M)$ is at most $1$ for
  $\gamma \ge 0$ and models with mean rewards in $[0, 1]$.
* `RealizableProblem.conditionalRegret_le_sum_decRef`: on every history, $\mathrm{Reg}_T$ is at most
  the sum of the coefficients relative to the estimates, plus $T$ times the slack $\eta$, plus
  $\gamma$ times the Hellinger estimation error $\mathrm{Est}_H$.
* `RealizableProblem.conditionalRegret_le_iSup_decRef`: for $\gamma \ge 0$ and estimates in a class
  $\widehat{\mathcal M}$, on every history $\mathrm{Reg}_T$ is at most $T$ times the supremum of
  $\mathrm{dec}_\gamma(\mathcal M, \bar M)$ over $\bar M \in \widehat{\mathcal M}$, plus
  $T \eta + \gamma \mathrm{Est}_H$.
* `RealizableProblem.measureReal_conditionalRegret_le`: the same with a bound $B$ in place of
  $\mathrm{Est}_H$, with probability at least $1 - \delta$, for an oracle with estimation bound $B$
  at confidence $\delta \ge 0$.

**Reading.** The learner never needs the true model: each round costs the coefficient against its
own estimate, and what the estimates miss is paid once, through the estimation error.

## Conventions

Rounds are numbered from $0$; the distribution and the estimate of round $t$ read the first $t$
rounds of the history. The supremum over a class of models is that of real numbers; for
$\gamma \ge 0$ and models with mean rewards in $[0, 1]$ the coefficients are at most $1$, so it is
the least upper bound when the class is not empty.

## References

* D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
  making*, lecture notes, arXiv:2312.16730v2, Section 7.4, Theorem 7.1 and Eq. (7.23).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.HellingerDistance

namespace Cslib.MachineLearning.DecisionMaking

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

/-- **The decision-estimation coefficient relative to a model is at most $1$ for mean rewards in
$[0, 1]$.** Let $\gamma \ge 0$, let $\mathcal M$ be a class of models with integrable rewards of
mean in $[0, 1]$ at every decision, and let $\bar M$ be a model. Then
$\mathrm{dec}_\gamma(\mathcal M, \bar M) \le 1$.

Source: derived here. -/
theorem decRef_le_one {γ : ℝ} (hγ : 0 ≤ γ) {𝓜 : Set (Model D O)}
    (h𝓜 : ∀ M ∈ 𝓜, M.HasBoundedMeans) (M' : Model D O) : decRef γ 𝓜 M' ≤ 1 := by
  have key : ∀ F : ProbabilityMeasure D → ℝ, (∀ p, F p ≤ 1) → ⨅ p, F p ≤ 1 := by
    intro F hF
    rcases isEmpty_or_nonempty (ProbabilityMeasure D) with he | ⟨⟨p⟩⟩
    · rw [Real.iInf_of_isEmpty]
      exact zero_le_one
    · by_cases hb : BddBelow (Set.range F)
      · exact (ciInf_le hb p).trans (hF p)
      · rw [Real.iInf_of_not_bddBelow hb]
        exact zero_le_one
  refine key _ fun p ↦ Real.iSup_le (fun M ↦ ?_) zero_le_one
  by_cases hi : Integrable (fun π ↦ (⨆ π', (M : Model D O).meanReward π') -
      (M : Model D O).meanReward π -
      γ * (2 * hellingerDist ((M : Model D O).kernel π) (M'.kernel π) ^ 2)) (p : Measure D)
  · refine (integral_mono hi (integrable_const 1) fun π ↦ ?_).trans (by simp)
    have : Nonempty D := ⟨π⟩
    have h1 : (⨆ π', (M : Model D O).meanReward π') ≤ 1 :=
      ciSup_le fun π' ↦ (h𝓜 M M.2 π').2.2
    have h2 := (h𝓜 M M.2 π).2.1
    have h3 : 0 ≤ γ * (2 * hellingerDist ((M : Model D O).kernel π) (M'.kernel π) ^ 2) := by
      positivity
    simp only
    linarith
  · rw [integral_undef hi]
    exact zero_le_one

/-- **The regret of estimation to decisions, on every history.** Consider a realizable problem of
decision making with structured observations: a class $\mathcal M$ of models with mean rewards in
$[0, 1]$ and optimal decisions, and a true model $M^\star \in \mathcal M$. Let the decisions be
countable or the space of rewards and observations countably generated. Let $\gamma$ and $\eta$ be
real numbers, $\hat M$ an online estimation oracle and $p$ a learner that follows estimation to
decisions with scale $\gamma$ and slack $\eta$. Then on every history of $T$ rounds the regret
$\mathrm{Reg}_T$, the sum over $t < T$ of the means of
$f^{M^\star}(\pi_{M^\star}) - f^{M^\star}(\pi)$ for $\pi \sim p_t$, satisfies

$$
\mathrm{Reg}_T \le \sum_{t < T} \mathrm{dec}_\gamma(\mathcal M, \hat M_t) + T \eta +
  \gamma\, \mathrm{Est}_H ,
$$

with $\hat M_t$ the estimate after the first $t$ rounds of that history and $\mathrm{Est}_H$ the
Hellinger estimation error of the run.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive
decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4, Theorem 7.1, in substance,
which takes the slack $\eta = 0$. -/
theorem RealizableProblem.conditionalRegret_le_sum_decRef
    [MeasurableSpace.CountableOrCountablyGenerated D (ℝ × O)] (P : RealizableProblem D O)
    {γ η : ℝ} {oracle : EstimationOracle D O} {p : Learner D O}
    (hp : IsE2DLearner γ P.models oracle η p) {T : ℕ} (h : History D O T) :
    P.conditionalRegret p h ≤
      (∑ t : Fin T, decRef γ P.models (oracle.estimate t fun i ↦ h (Fin.castLE t.isLt.le i))) +
        T * η + γ * estimationError P.truth p oracle T h := by
  have hround : ∀ t : Fin T,
      ∫ π, (P.truth.val.meanReward (P.optimal P.truth) - P.truth.val.meanReward π)
          ∂(p.kernel t fun i ↦ h (Fin.castLE t.isLt.le i)) ≤
        decRef γ P.models (oracle.estimate t fun i ↦ h (Fin.castLE t.isLt.le i)) + η +
          γ * ∫ π, 2 * hellingerDist (P.truth.val.kernel π)
              ((oracle.estimate t fun i ↦ h (Fin.castLE t.isLt.le i)).kernel π) ^ 2
            ∂(p.kernel t fun i ↦ h (Fin.castLE t.isLt.le i)) := fun t ↦ by
    rw [← Model.iSup_meanReward_eq _ (P.isOptimal P.truth)]
    exact hp.integral_le P.truth.2 (P.bounded P.truth) t _
  calc P.conditionalRegret p h ≤ ∑ t : Fin T,
        (decRef γ P.models (oracle.estimate t fun i ↦ h (Fin.castLE t.isLt.le i)) + η +
          γ * ∫ π, 2 * hellingerDist (P.truth.val.kernel π)
              ((oracle.estimate t fun i ↦ h (Fin.castLE t.isLt.le i)).kernel π) ^ 2
            ∂(p.kernel t fun i ↦ h (Fin.castLE t.isLt.le i))) :=
        sum_le_sum fun t _ ↦ hround t
    _ = _ := by
        rw [estimationError, mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]

/-- **The regret of estimation to decisions with estimates in a class of models, on every history.**
Consider a realizable problem of decision making with structured observations: a class $\mathcal M$
of models with mean rewards in $[0, 1]$ and optimal decisions, and a true model
$M^\star \in \mathcal M$. Let the decisions be countable or the space of rewards and observations
countably generated. Let $\gamma \ge 0$, let $\hat M$ be an online estimation oracle whose estimates
lie in a class $\widehat{\mathcal M}$, and let $p$ be a learner that follows estimation to decisions
with scale $\gamma$ and slack $\eta$. Then on every history of $T$ rounds the regret satisfies

$$
\mathrm{Reg}_T \le T \sup_{\bar M \in \widehat{\mathcal M}} \mathrm{dec}_\gamma(\mathcal M, \bar M)
  + T \eta + \gamma\, \mathrm{Est}_H .
$$

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive
decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4, Theorem 7.1, in substance,
which takes the slack $\eta = 0$. -/
theorem RealizableProblem.conditionalRegret_le_iSup_decRef
    [MeasurableSpace.CountableOrCountablyGenerated D (ℝ × O)] (P : RealizableProblem D O)
    {γ η : ℝ} (hγ : 0 ≤ γ) {oracle : EstimationOracle D O} {𝓜' : Set (Model D O)}
    (h𝓜' : oracle.EstimatesIn 𝓜') {p : Learner D O} (hp : IsE2DLearner γ P.models oracle η p)
    {T : ℕ} (h : History D O T) :
    P.conditionalRegret p h ≤
      T * (⨆ M' : 𝓜', decRef γ P.models M') + T * η + γ * estimationError P.truth p oracle T h := by
  have hbdd : BddAbove (Set.range fun M' : 𝓜' ↦ decRef γ P.models (M' : Model D O)) :=
    ⟨1, Set.forall_mem_range.2 fun M' ↦ decRef_le_one hγ (fun M hM ↦ P.bounded ⟨M, hM⟩) M'⟩
  have hsum : (∑ t : Fin T,
      decRef γ P.models (oracle.estimate t fun i ↦ h (Fin.castLE t.isLt.le i))) ≤
        T * ⨆ M' : 𝓜', decRef γ P.models M' := by
    calc _ ≤ ∑ _t : Fin T, ⨆ M' : 𝓜', decRef γ P.models (M' : Model D O) :=
          sum_le_sum fun t _ ↦ le_ciSup hbdd ⟨_, h𝓜' t _⟩
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := P.conditionalRegret_le_sum_decRef hp h
  linarith

/-- **The regret of estimation to decisions with high probability.** Consider a realizable problem
of decision making with structured observations: a class $\mathcal M$ of models with mean rewards in
$[0, 1]$ and optimal decisions, and a true model $M^\star \in \mathcal M$. Let the decisions be
countable or the space of rewards and observations countably generated. Let $\gamma \ge 0$ and
$\delta \ge 0$, let $\hat M$ be an online estimation oracle whose estimates lie in a class
$\widehat{\mathcal M}$ and which has estimation bound $B$ at confidence $\delta$ over $T$ rounds,
and let $p$ be a learner that follows estimation to decisions with scale $\gamma$ and slack $\eta$.
Then, with probability at least $1 - \delta$ under the law of the history of $T$ rounds,

$$
\mathrm{Reg}_T \le T \sup_{\bar M \in \widehat{\mathcal M}} \mathrm{dec}_\gamma(\mathcal M, \bar M)
  + T \eta + \gamma B .
$$

When $\widehat{\mathcal M}$ is the set of the mixtures of models of $\mathcal M$, the supremum is
the decision-estimation coefficient $\mathrm{dec}_\gamma(\mathcal M)$ of the class.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive
decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4, Theorem 7.1 and Eq. (7.23), in
substance. -/
theorem RealizableProblem.measureReal_conditionalRegret_le
    [MeasurableSpace.CountableOrCountablyGenerated D (ℝ × O)] (P : RealizableProblem D O)
    {γ η δ B : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) {oracle : EstimationOracle D O}
    {𝓜' : Set (Model D O)} (h𝓜' : oracle.EstimatesIn 𝓜') {p : Learner D O}
    (hp : IsE2DLearner γ P.models oracle η p) {T : ℕ}
    (hbound : HasEstimationBound P.models oracle T δ B) :
    1 - δ ≤ (historyLaw P.truth p T).real {h | P.conditionalRegret p h ≤
      T * (⨆ M' : 𝓜', decRef γ P.models M') + T * η + γ * B} := by
  set S : Set (History D O T) := {h | P.conditionalRegret p h ≤
    T * (⨆ M' : 𝓜', decRef γ P.models M') + T * η + γ * B} with hS
  have hmeas : MeasurableSet S := measurableSet_le (P.measurable_conditionalRegret p T)
    measurable_const
  have hcompl : (historyLaw P.truth p T).real Sᶜ ≤ δ := by
    refine ENNReal.toReal_le_of_le_ofReal hδ ((measure_mono fun h hh ↦ ?_).trans
      (hbound P.truth P.truth.2 p))
    have h1 := P.conditionalRegret_le_iSup_decRef hγ h𝓜' hp h
    have h2 : T * (⨆ M' : 𝓜', decRef γ P.models M') + T * η + γ * B < P.conditionalRegret p h :=
      not_le.1 hh
    change B < estimationError P.truth.val p oracle T h
    by_contra hle
    have h3 := mul_le_mul_of_nonneg_left (not_lt.1 hle) hγ
    linarith
  have := probReal_compl_eq_one_sub (μ := historyLaw P.truth p T) hmeas
  linarith

end Cslib.MachineLearning.DecisionMaking
