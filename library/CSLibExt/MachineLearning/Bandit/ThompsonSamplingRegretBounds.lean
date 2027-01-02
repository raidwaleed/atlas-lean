/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.LinearBanditInformationRatio
public import CSLibExt.MachineLearning.Bandit.InformationRatioRegret
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

import MathlibExt.Probability.Statistics.Survival.Lenglart

/-!
# Regret bounds for Thompson sampling under three kinds of feedback

On a probability space, let $\mathcal A$ be a finite nonempty action set with measurable singletons
and $\mathcal Y$ a nonempty standard Borel outcome space. Suppose Thompson sampling uses fresh
randomization, the optimal action, outcomes and randomizations are measurable, and the measurable
reward $R$ has values in $[c,c+1]$. Let $\delta_t$ be the posterior expected reward gap of round
$t$, $g_t$ the posterior information gain about the optimal action $A^*$ and
$\Gamma_t=\delta_t^2/g_t$ the posterior information ratio, with the value $0$ when $g_t \le 0$ and
$\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and $\delta_t \ne 0$. If $\Gamma\ge0$ and
$\Gamma_t \le \Gamma$ almost surely for every $t<T$, then the Bayesian regret
$\mathbb E\sum_{t<T}(R(Y_{t,A^*})-R(Y_{t,A_t}))$ is at most $\sqrt{\Gamma T H(A^*)}$, where $H(A^*)$
is the entropy of the law of $A^*$. Its three feedback consequences are:

* with $K$ actions, the regret of $T$ rounds is at most $\sqrt{K T H(A^*)/2}$, and at most
  $\sqrt{K T \log K/2}$;
* with linear mean rewards in $\mathbb{R}^d$, for a measurable random model $p^*$ of which $A^*$ is
  a measurable function, with bounded measurable mean rewards $m_a(p^*)$ that are the conditional
  means of the rewards given the history and $p^*$ and linear in features $x_a \in \mathbb{R}^d$ of
  the actions, it is at most $\sqrt{d T H(A^*)/2}$, and at most $\sqrt{d T \log K/2}$;
* with full information, where every action reveals the same observation, $Y_{t,a} = (a, W_t)$,
  $\Gamma_t \le 1/2$ and the regret is at most $\sqrt{T H(A^*)/2}$.

**Full information.** Attaching a fixed action label to the observation leaves every divergence
unchanged, so the posterior divergence $D_b$ of the outcome of $a$ given $A^* = b$ from its
unconditioned posterior law does not depend on $a$, and with $\alpha_b$ the posterior probability
that $b$ is optimal the information identity gives $g_t = \sum_b \alpha_b D_b$. The bounded-reward
mean inequality and the Cauchy–Schwarz inequality give
$\delta_t \le \sum_a \alpha_a \sqrt{D_a/2} \le \sqrt{g_t/2}$.

* `posteriorInfoRatio_le_half_of_fullInfo`: $\Gamma_t \le 1/2$ under posterior sampling with full
  information.
* `IsThompsonSampling.integral_sum_regret_le`, `IsThompsonSampling.integral_sum_regret_le_card`,
  `IsThompsonSampling.integral_sum_regret_le_dim`,
  `IsThompsonSampling.integral_sum_regret_le_fullInfo`: the regret bounds.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), Section 5, Proposition 1, Section 6.2, Fact 9, and Sections
  6.3 to 6.5, Propositions 3 to 5, in substance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter InformationTheory
open scoped ENNReal

namespace Cslib.MachineLearning.PosteriorInformationRatio

-- Attaching a fixed first coordinate leaves the divergence unchanged.
private lemma klDiv_map_prodMk {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (c : γ)
    (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map (Prod.mk c)) (ν.map (Prod.mk c)) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν measurable_prodMk_left) ?_
  have h := klDiv_map_le (μ.map (Prod.mk c)) (ν.map (Prod.mk c)) measurable_snd
  rwa [Measure.map_map measurable_snd measurable_prodMk_left,
    Measure.map_map measurable_snd measurable_prodMk_left,
    show (Prod.snd ∘ Prod.mk c : β → β) = id from rfl, Measure.map_id, Measure.map_id] at h

section FullInformation

variable {Ω 𝒜 𝒲 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
  [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
  {P : Measure Ω} [IsFiniteMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜}
  {Y : ℕ → Ω → 𝒜 → 𝒜 × 𝒲} {t : ℕ}

-- With full information, the posterior law is carried by outcome vectors of the form
-- `a ↦ (a, w)`.
private lemma ae_posteriorJointLaw_fullInfo (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s)) {W : ℕ → Ω → 𝒲}
    (hfull : ∀ s ω a, Y s ω a = (a, W s ω)) (a₀ : 𝒜) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂posteriorJointLaw P Astar A Y t (history A Y t ω),
      ∀ a, x.2.2 a = (a, (x.2.2 a₀).2) := by
  have hH := measurable_history hA hY t
  have hY' : Measurable fun ω => (A t ω, Astar ω, Y t ω) := (hA t).prodMk (hAstar.prodMk (hY t))
  have hB : MeasurableSet {x : 𝒜 × 𝒜 × (𝒜 → 𝒜 × 𝒲) | ∀ a, x.2.2 a = (a, (x.2.2 a₀).2)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun a => measurableSet_eq_fun ?_ ?_
    · exact (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)
    · exact measurable_const.prodMk (measurable_snd.comp
        ((measurable_pi_apply a₀).comp (measurable_snd.comp measurable_snd)))
  have hzero : (P.map (history A Y t) ⊗ₘ posteriorJointLaw P Astar A Y t)
      (Set.univ ×ˢ {x | ∀ a, x.2.2 a = (a, (x.2.2 a₀).2)}ᶜ) = 0 := by
    rw [posteriorJointLaw, compProd_map_condDistrib hH.aemeasurable hY'.aemeasurable,
      Measure.map_apply (hH.prodMk hY') (MeasurableSet.univ.prod hB.compl)]
    refine measure_mono_null (fun ω hω => ?_) measure_empty
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, Set.mem_compl_iff,
      Set.mem_ofPred_eq, true_and, hfull, not_forall] at hω
    obtain ⟨a, ha⟩ := hω
    exact ha trivial
  rw [Measure.compProd_apply_prod MeasurableSet.univ hB.compl, Measure.restrict_univ,
    lintegral_eq_zero_iff ((posteriorJointLaw P Astar A Y t).measurable_coe hB.compl)] at hzero
  filter_upwards [ae_of_ae_map hH.aemeasurable hzero] with ω hω
  exact measure_eq_zero_iff_ae_notMem.1 hω |>.mono fun x hx => by simpa using hx

/-- **With full information, for a finite measure space, a finite nonempty set of actions with
measurable singletons, a nonempty standard Borel space $\mathcal W$ of observations, outcomes
$Y_{t,a} = (a, W_t)$ in $\mathcal A \times \mathcal W$ for an observation $W_t$ common to every
action, measurable optimal action, actions and outcomes, a round $t$ that follows posterior sampling
and a measurable reward $R$ with values in $[c, c + 1]$: almost surely $\Gamma_t \le 1/2$, where
$\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio of round $t$, with $\delta_t$ the
posterior expected reward gap and $g_t$ the posterior information gain about $A^*$, with the value
$0$ when $g_t \le 0$ and $\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and
$\delta_t \ne 0$.** Let $(\Omega, P)$ be a finite measure space, $\mathcal A$ a finite nonempty set
of actions with measurable singletons, $\mathcal W$ a nonempty standard Borel space,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to (\mathcal A \times \mathcal W)^{\mathcal A}$ the vector of outcomes of all
actions, with $Y_{t,a} = (a, W_t)$ for an observation $W_t$ common to all actions;
$\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio, with $\delta_t$ the posterior
expected reward gap and $g_t$ the posterior information gain about $A^*$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Proposition 4, in substance. -/
theorem posteriorInfoRatio_le_half_of_fullInfo (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s))
    (hTS : IsPosteriorSampling P Astar A Y t) {W : ℕ → Ω → 𝒲}
    (hfull : ∀ s ω a, Y s ω a = (a, W s ω)) {R : 𝒜 × 𝒲 → ℝ} (hR : Measurable R) {c : ℝ}
    (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (1 / 2) := by
  have hRb : ∀ y, |R y| ≤ |c| + 1 := fun y => by
    rw [abs_le]
    constructor <;> linarith [(hRc y).1, (hRc y).2, abs_nonneg c, neg_abs_le c, le_abs_self c]
  let a₀ : 𝒜 := (inferInstance : Nonempty 𝒜).some
  filter_upwards [posteriorGap_ae_eq_sum hAstar hA hY hTS hR hRb,
    posteriorInfoGain_ae_eq_sum_posteriorMutualInfo hAstar hA hY hTS,
    ae_posteriorJointLaw_fullInfo hAstar hA hY hfull a₀] with ω hδ hg hstr
  set L := posteriorJointLaw P Astar A Y t (history A Y t ω) with hL
  set α := posteriorProb P Astar A Y t (history A Y t ω) with hα
  have hα0 : ∀ a, 0 ≤ α a := fun a => measureReal_nonneg
  have hwm : Measurable fun x : 𝒜 × 𝒜 × (𝒜 → 𝒜 × 𝒲) => (x.2.2 a₀).2 :=
    measurable_snd.comp ((measurable_pi_apply a₀).comp (measurable_snd.comp measurable_snd))
  -- all outcome laws are images of laws of the common observation
  have hmap : ∀ (μ : Measure (𝒜 × 𝒜 × (𝒜 → 𝒜 × 𝒲))), μ ≪ L → ∀ a,
      μ.map (fun x => x.2.2 a) = (μ.map fun x => (x.2.2 a₀).2).map (Prod.mk a) := by
    intro μ hμ a
    rw [Measure.map_map measurable_prodMk_left hwm]
    have hae : ∀ᵐ x ∂μ, ∀ a, x.2.2 a = (a, (x.2.2 a₀).2) := hμ.ae_le hstr
    exact Measure.map_congr (hae.mono fun x hx => hx a)
  have hD : ∀ a b, klDiv (posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) a b)
      (posteriorOutcomeLaw P Astar A Y t (history A Y t ω) a) =
      klDiv (posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) b b)
        (posteriorOutcomeLaw P Astar A Y t (history A Y t ω) b) := by
    intro a b
    simp only [posteriorCondOutcomeLaw, posteriorOutcomeLaw, ← hL]
    rw [hmap _ cond_absolutelyContinuous a, hmap L (fun _ h => h) a,
      hmap _ cond_absolutelyContinuous b, hmap L (fun _ h => h) b, klDiv_map_prodMk,
      klDiv_map_prodMk]
  have hsum : ∑ a ∈ Finset.univ.filter (fun a => 0 < α a), α a = 1 := by
    rw [Finset.sum_filter_of_ne fun a _ h => lt_of_le_of_ne (hα0 a) (Ne.symm h)]
    have h1 : Measurable fun x : 𝒜 × 𝒜 × (𝒜 → 𝒜 × 𝒲) => x.2.1 :=
      measurable_fst.comp measurable_snd
    have := sum_measureReal_preimage_singleton (μ := L) Finset.univ
      fun a _ => h1 (measurableSet_singleton a)
    simp only [Finset.coe_univ, Set.preimage_univ, probReal_univ] at this
    exact this
  set D : 𝒜 → ℝ := fun b => (klDiv (posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) b b)
    (posteriorOutcomeLaw P Astar A Y t (history A Y t ω) b)).toReal with hDdef
  set S := Finset.univ.filter (fun a => 0 < α a) with hS
  have hgeq : posteriorInfoGain P Astar A Y t ω = ∑ b ∈ S, α b * D b := by
    rw [hg.2]
    calc _ = ∑ a ∈ S, α a * ∑ b ∈ S, α b * D b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hD a b]
          ring
      _ = (∑ a ∈ S, α a) * ∑ b ∈ S, α b * D b := by rw [Finset.sum_mul]
      _ = _ := by rw [hsum, one_mul]
  have hΔ : ∀ a ∈ S, posteriorMeanShift P Astar A Y t R (history A Y t ω) a a ^ 2 ≤ D a / 2 := by
    intro a ha
    have hpos := (Finset.mem_filter.1 ha).2
    have := cond_isProbabilityMeasure (μ := L) (s := {x | x.2.1 = a})
      (ENNReal.toReal_pos_iff.1 hpos).1.ne'
    have : IsProbabilityMeasure (posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) a a) := by
      unfold posteriorCondOutcomeLaw; infer_instance
    exact sq_integral_sub_integral_le
      (klDiv_posteriorCondOutcomeLaw_ne_top P Astar A Y t _ a hpos) hR hRc
  have key : posteriorGap P Astar A Y R t ω ^ 2 ≤ 1 / 2 * posteriorInfoGain P Astar A Y t ω := by
    rw [hδ, hgeq]
    set Δ := fun a => posteriorMeanShift P Astar A Y t R (history A Y t ω) a a with hΔdef
    calc (∑ a ∈ S, α a * Δ a) ^ 2 = (∑ a ∈ S, √(α a) * (√(α a) * Δ a)) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_assoc, Real.mul_self_sqrt (hα0 a)]
      _ ≤ (∑ a ∈ S, √(α a) ^ 2) * ∑ a ∈ S, (√(α a) * Δ a) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ∑ a ∈ S, α a * Δ a ^ 2 := by
          simp_rw [mul_pow, Real.sq_sqrt (hα0 _)]
          rw [hsum, one_mul]
      _ ≤ ∑ a ∈ S, α a * (D a / 2) :=
          Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hΔ a ha) (hα0 a)
      _ = 1 / 2 * ∑ b ∈ S, α b * D b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
  unfold posteriorInfoRatio
  split_ifs with hpos hzero
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hpos]
    exact key
  · exact zero_le
  · exfalso
    apply hzero
    have : posteriorGap P Astar A Y R t ω ^ 2 ≤ 0 :=
      key.trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (not_lt.1 hpos))
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

end FullInformation

section Regret

variable {Ω 𝒜 𝒴 𝒰 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
  [MeasurableSpace 𝒰] [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜]
  [StandardBorelSpace 𝒴] [Nonempty 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
  {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰}
  {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} {R : 𝒴 → ℝ}

omit [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
-- A reward with values in an interval of length one is bounded.
private lemma abs_le_of_mem_Icc {c : ℝ} (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) (y : 𝒴) :
    |R y| ≤ |c| + 1 := by
  apply MathlibExt.Probability.Statistics.Lenglart.abs_le_of_mem_Icc
  exact ⟨by linarith [(hRc y).1], (hRc y).2⟩

omit [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
-- The regret bound with ratio `r / 2`, and its form with `log K`.
private lemma integral_sum_regret_le_half (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s)) (hR : Measurable R) {c : ℝ}
    (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) {r : ℝ} (hr : 0 ≤ r) (T : ℕ)
    (hΓ : ∀ t < T, ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (r / 2)) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
        √(r * T * optimalEntropy P Astar / 2) ∧
      ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
        √(r * T * log (Fintype.card 𝒜) / 2) := by
  have h1 := integral_sum_regret_le hAstar hA hY hR (abs_le_of_mem_Icc hRc) (by positivity) hΓ
  have h2 := integral_sum_regret_le_log_card hAstar hA hY hR (abs_le_of_mem_Icc hRc)
    (by positivity) hΓ
  constructor
  · convert h1 using 2
    ring
  · convert h2 using 2
    ring

omit [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
/-- **For a probability space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes, a measurable space of randomizations, Thompson sampling
with fresh randomization, measurable optimal action, outcomes and randomizations, a measurable
reward $R$ with values in $[c, c + 1]$, a real $\Gamma \ge 0$ and $T$ rounds with
$\Gamma_t \le \Gamma$ almost surely for every $t < T$, where $\Gamma_t = \delta_t^2 / g_t$ is the
posterior information ratio of round $t$, with $\delta_t$ the posterior expected reward gap and
$g_t$ the posterior information gain about $A^*$, with the value $0$ when $g_t \le 0$ and
$\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and $\delta_t \ne 0$: the regret of $T$
rounds is $\mathbb E\sum_{t<T}(R(Y_{t,A^*})-R(Y_{t,A_t}))$ and is at most $\sqrt{\Gamma T H(A^*)}$,
with $H(A^*)$ the entropy of the law of $A^*$.** Let $(\Omega, P)$ be a probability space,
$\mathcal A$ a finite nonempty set of $K$ actions with measurable singletons, $\mathcal Y$ a
nonempty standard Borel space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal action and, for
each round $t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played,
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions and $U_t$ the
randomization of Thompson sampling; $R$ is a measurable reward with values in an interval
$[c, c + 1]$, $H(A^*)$ the entropy of $A^*$ in nats, and the regret of $T$ rounds is
$\mathbb{E} \sum_{t < T} (R(Y_{t,A^*}) - R(Y_{t,A_t}))$; $\Gamma_t = \delta_t^2 / g_t$ is the
posterior information ratio of round $t$, with $\delta_t$ the posterior expected reward gap, $g_t$
the posterior information gain about $A^*$, and with the value $0$ when $g_t \le 0$ and
$\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and $\delta_t \ne 0$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 5, Proposition 1, in substance. -/
theorem IsThompsonSampling.integral_sum_regret_le (hTS : IsThompsonSampling P Astar A Y U φ)
    (hAstar : Measurable Astar) (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s))
    (hR : Measurable R) {c : ℝ} (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    {T : ℕ} (hΓ : ∀ t < T, ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal Γ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
      √(Γ * T * optimalEntropy P Astar) :=
  Cslib.MachineLearning.PosteriorInformationRatio.integral_sum_regret_le hAstar
    (hTS.1.measurable_action hY hU) hY hR (abs_le_of_mem_Icc hRc) hΓ0 hΓ

/-- **For a probability space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes, a measurable space of randomizations, Thompson sampling
with fresh randomization, measurable optimal action, outcomes and randomizations and a measurable
reward $R$ with values in $[c, c + 1]$: the regret of $T$ rounds is
$\mathbb E\sum_{t<T}(R(Y_{t,A^*})-R(Y_{t,A_t}))$ and is at most $\sqrt{K T H(A^*)/2}$ and at most
$\sqrt{K T \log K/2}$, where $K$ is the number of actions and $H(A^*)$ the entropy of the law of
$A^*$.** Let $(\Omega, P)$ be a probability space, $\mathcal A$ a finite nonempty set of $K$ actions
with measurable singletons, $\mathcal Y$ a nonempty standard Borel space of outcomes,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played, $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions and $U_t$ the randomization of Thompson sampling; $R$ is a
measurable reward with values in an interval $[c, c + 1]$, $H(A^*)$ the entropy of $A^*$ in nats,
and the regret of $T$ rounds is $\mathbb{E} \sum_{t < T} (R(Y_{t,A^*}) - R(Y_{t,A_t}))$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.3, Proposition 3, with Section 5,
Proposition 1, in substance. -/
theorem IsThompsonSampling.integral_sum_regret_le_card
    (hTS : IsThompsonSampling P Astar A Y U φ) (hAstar : Measurable Astar)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) (hR : Measurable R) {c : ℝ}
    (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
        √(Fintype.card 𝒜 * T * optimalEntropy P Astar / 2) ∧
      ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
        √(Fintype.card 𝒜 * T * log (Fintype.card 𝒜) / 2) :=
  integral_sum_regret_le_half hAstar (hTS.1.measurable_action hY hU) hY hR hRc
    (Nat.cast_nonneg _) T fun t _ =>
      hTS.posteriorInfoRatio_le_card_div_two hAstar hY hU hR hRc t

/-- **For a probability space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes, a measurable space of randomizations, Thompson sampling
with fresh randomization, a model with linear mean rewards in $\mathbb{R}^d$, measurable outcomes
and randomizations and a measurable reward $R$ with values in $[c, c + 1]$: the regret of $T$ rounds
is $\mathbb E\sum_{t<T}(R(Y_{t,A^*})-R(Y_{t,A_t}))$ and is at most $\sqrt{d T H(A^*)/2}$ and at most
$\sqrt{d T \log K/2}$, where $K$ is the number of actions and $H(A^*)$ the entropy of the law of
$A^*$.** Let $(\Omega, P)$ be a probability space, $\mathcal A$ a finite nonempty set of $K$ actions
with measurable singletons, $\mathcal Y$ a nonempty standard Borel space of outcomes,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played, $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions and $U_t$ the randomization of Thompson sampling; $R$ is a
measurable reward with values in an interval $[c, c + 1]$, $H(A^*)$ the entropy of $A^*$ in nats,
and the regret of $T$ rounds is $\mathbb{E} \sum_{t < T} (R(Y_{t,A^*}) - R(Y_{t,A_t}))$. The random
model $p^*$ is measurable, $A^*$ is measurable with respect to $p^*$, the mean functions $m_a$ are
measurable and uniformly bounded, $E[R(Y_{t,a}) \mid \mathcal F_t \vee \sigma(p^*)] = m_a(p^*)$
almost surely, and for every model $p$ some $\theta_p \in \mathbb R^d$ gives
$m_a(p)=\langle x_a,\theta_p\rangle$ for every action $a$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.5, Proposition 5, with Section 5,
Proposition 1, in substance. -/
theorem IsThompsonSampling.integral_sum_regret_le_dim {𝔐 : Type*} [MeasurableSpace 𝔐] {d : ℕ}
    {pstar : Ω → 𝔐} {m : 𝒜 → 𝔐 → ℝ} {x : 𝒜 → EuclideanSpace ℝ (Fin d)}
    (hTS : IsThompsonSampling P Astar A Y U φ) (hM : IsLinearMeanModel P Astar A Y R pstar m x)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s))
    (hR : Measurable R) {c : ℝ} (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
        √(d * T * optimalEntropy P Astar / 2) ∧
      ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
        √(d * T * log (Fintype.card 𝒜) / 2) := by
  have hAstar : Measurable Astar :=
    hM.measurable_optimal.mono hM.measurable_model.comap_le le_rfl
  exact integral_sum_regret_le_half hAstar (hTS.1.measurable_action hY hU) hY hR hRc
    (Nat.cast_nonneg _) T fun t _ =>
      hTS.posteriorInfoRatio_le_dim_div_two hM hY hU hR hRc t

end Regret

/-- **For a probability space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space $\mathcal W$ of observations, a measurable space of randomizations,
Thompson sampling with fresh randomization and full information, $Y_{t,a} = (a, W_t)$ for an
observation $W_t$ common to every action, measurable optimal action, outcomes and randomizations and
a measurable reward $R$ with values in $[c, c + 1]$: the regret of $T$ rounds is
$\mathbb E\sum_{t<T}(R(Y_{t,A^*})-R(Y_{t,A_t}))$ and is at most $\sqrt{T H(A^*)/2}$, where $H(A^*)$
is the entropy of the law of $A^*$.** Let $(\Omega, P)$ be a probability space, $\mathcal A$ a
finite nonempty set of $K$ actions with measurable singletons, and $\mathcal W$ a nonempty standard
Borel space of observations. Let $A^* : \Omega \to \mathcal A$ be the optimal action and, for each
round $t = 0, 1, \dots$, let $A_t : \Omega \to \mathcal A$ be the action played and
$Y_t : \Omega \to (\mathcal A \times \mathcal W)^{\mathcal A}$ the vector of outcomes, with
$Y_{t,a}=(a,W_t)$ for an observation $W_t$ common to every action; $U_t$ is the randomization of
Thompson sampling. The reward $R$ is measurable with values in an interval $[c, c + 1]$, $H(A^*)$
the entropy of $A^*$ in nats, and the regret of $T$ rounds is
$\mathbb{E} \sum_{t < T} (R(Y_{t,A^*}) - R(Y_{t,A_t}))$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Proposition 4, with Section 5,
Proposition 1, in substance. -/
theorem IsThompsonSampling.integral_sum_regret_le_fullInfo {Ω 𝒜 𝒲 𝒰 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒲] [MeasurableSpace 𝒰]
    [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒲] [Nonempty 𝒲]
    {P : Measure Ω} [IsProbabilityMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜}
    {Y : ℕ → Ω → 𝒜 → 𝒜 × 𝒲} {U : ℕ → Ω → 𝒰} {φ : (t : ℕ) → (Fin t → 𝒜 × (𝒜 × 𝒲)) × 𝒰 → 𝒜}
    {R : 𝒜 × 𝒲 → ℝ} (hTS : IsThompsonSampling P Astar A Y U φ) (hAstar : Measurable Astar)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) {W : ℕ → Ω → 𝒲}
    (hfull : ∀ s ω a, Y s ω a = (a, W s ω)) (hR : Measurable R) {c : ℝ}
    (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
      √(T * optimalEntropy P Astar / 2) := by
  have hA := hTS.1.measurable_action hY hU
  have h := (integral_sum_regret_le_half hAstar hA hY hR hRc zero_le_one T fun t _ => by
    simpa using posteriorInfoRatio_le_half_of_fullInfo hAstar hA hY
      (hTS.isPosteriorSampling hAstar hY hU t) hfull hR hRc).1
  simpa using h

end Cslib.MachineLearning.PosteriorInformationRatio
