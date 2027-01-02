/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ProbabilityMatchingIdentities
public import MathlibExt.InformationTheory.DonskerVaradhanSubgaussian
public import MathlibExt.LinearAlgebra.Matrix.TraceSqLeRankFrobenius

/-!
# The information ratio bound for posterior sampling under linear mean rewards

On a finite measure space, let $\mathcal A$ be a finite nonempty action set with measurable
singletons, $\mathcal Y$ a nonempty standard Borel outcome space, and let the optimal action $A^*$,
actions and outcomes be measurable. In a round $t$ following posterior sampling, suppose almost
surely that the posterior mean-reward vectors $(\int R \,dQ_{a\mid b})_{a\in\mathcal A}$, for every
optimal action $b$ of positive posterior probability, lie in a fixed subspace $V$ of
$\mathbb R^{\mathcal A}$, where $R$ is measurable with values in $[c,c+1]$ and $Q_{a \mid b}$ is the
posterior law of the outcome of $a$ given $A^* = b$. Then the posterior information ratio
$\Gamma_t=\delta_t^2/g_t$, where $\delta_t$ is the posterior expected reward gap and $g_t$ the
posterior information gain about $A^*$, with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and
the value $\infty$ when $g_t \le 0$ and $\delta_t \ne 0$, is almost surely at most $\dim V/2$:

$$\Gamma_t \le \frac{\dim V}{2}.$$

With $V = \mathbb{R}^{\mathcal A}$ the hypothesis holds for every law, and $\Gamma_t \le K / 2$
for $K$ actions. When the posterior mean rewards are linear in features of the actions in
$\mathbb{R}^d$, $\Gamma_t \le d / 2$.

**Proof.** With $\alpha_a$ the posterior probability that $a$ is optimal, the mean shifts
$\Delta_{ab}$ of `PosteriorLaws` and $M_{ab} = \sqrt{\alpha_a \alpha_b} \Delta_{ab}$, the regret
identity gives $\delta_t = \operatorname{tr} M$. The bounded-reward mean inequality gives
$\Delta_{ab}^2 \le D(Q_{a \mid b} \,\|\, Q_a) / 2$; it follows from the Donsker–Varadhan bound for
sub-Gaussian functions of `DonskerVaradhanSubgaussian` and Mathlib's Hoeffding lemma. The
information identity then gives $g_t \ge 2 \|M\|_F^2$. The columns of $M$ lie in a scaled copy of
$V$, and `TraceSqLeRankFrobenius` gives
$\delta_t^2 \le \dim V \, \|M\|_F^2 \le (\dim V / 2) \, g_t$.

* `sq_integral_sub_integral_le`: the bounded-reward mean inequality.
* `posteriorInfoRatio_le_finrank_div_two`: the bound for a subspace.
* `posteriorInfoRatio_le_card_div_two`: $K / 2$.
* `posteriorInfoRatio_le_dim_div_two`: $d / 2$ under linear posterior mean rewards.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), Section 6.2, Facts 9 and 10, Section 6.3, Proposition 3,
  and Section 6.5, Proposition 5, in substance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter InformationTheory Module
open scoped ENNReal NNReal
open MathlibExt.InformationTheory.DonskerVaradhanSubgaussian

namespace Cslib.MachineLearning.PosteriorInformationRatio

/-- **For probability measures $\mu$ and $\nu$ on a measurable space with Kullback–Leibler
divergence $D(\mu \,\|\, \nu)$ finite and a measurable function $R$ with values in an interval
$[c, c + 1]$: $(\int R \, d\mu - \int R \, d\nu)^2 \le D(\mu \,\|\, \nu) / 2$.**

Hoeffding's lemma makes $R$ sub-Gaussian with variance proxy $1/4$ under $\nu$, and the
Donsker–Varadhan bound for sub-Gaussian functions applies.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.2, Fact 9, in substance. Derived here:
the statement from the sub-Gaussian bound. -/
theorem sq_integral_sub_integral_le {β : Type*} [MeasurableSpace β] {μ ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hKL : klDiv μ ν ≠ ∞) {R : β → ℝ}
    (hR : Measurable R) {c : ℝ} (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) :
    (∫ y, R y ∂μ - ∫ y, R y ∂ν) ^ 2 ≤ (klDiv μ ν).toReal / 2 := by
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := ν) hR.aemeasurable
    (Eventually.of_forall hRc)
  have h := (abs_integral_sub_integral_le_sqrt hKL hR hsub).2
  have hc : ((‖c + 1 - c‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    rw [add_sub_cancel_left, nnNorm_one]
    norm_num
  rw [hc] at h
  have h0 : 0 ≤ (klDiv μ ν).toReal / 2 := by positivity
  calc (∫ y, R y ∂μ - ∫ y, R y ∂ν) ^ 2 = |∫ y, R y ∂μ - ∫ y, R y ∂ν| ^ 2 := (sq_abs _).symm
    _ ≤ (√(2 * ((1 / 4 : ℝ≥0) : ℝ) * (klDiv μ ν).toReal)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (klDiv μ ν).toReal / 2 := by
        rw [sq_sqrt (by positivity)]
        push_cast
        ring

variable {Ω 𝒜 𝒴 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
  [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  {P : Measure Ω} [IsFiniteMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴}
  {t : ℕ}

-- The posterior mean rewards of all actions form the mixture of those given the optimal action.
private lemma integral_posteriorOutcomeLaw_eq_sum (h : Fin t → 𝒜 × 𝒴) (a : 𝒜) {R : 𝒴 → ℝ}
    (hR : Measurable R) {c : ℝ} (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) :
    ∫ y, R y ∂posteriorOutcomeLaw P Astar A Y t h a =
      ∑ b, posteriorProb P Astar A Y t h b *
        ∫ y, R y ∂posteriorCondOutcomeLaw P Astar A Y t h a b := by
  have hint : ∀ μ : Measure 𝒴, IsFiniteMeasure μ → Integrable R μ := fun μ _ =>
    Integrable.of_bound (C := |c| + 1) hR.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hRc y).1, (hRc y).2, abs_nonneg c, neg_abs_le c, le_abs_self c])
  rw [posteriorOutcomeLaw_eq_sum h a, integral_finsetSum_measure fun b _ =>
    (hint _ (by unfold posteriorCondOutcomeLaw; infer_instance)).smul_measure
      ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal
    (show (0 : ℝ) ≤ posteriorProb P Astar A Y t h b from measureReal_nonneg), smul_eq_mul]

-- At a history whose posterior mean rewards given each likely optimal action lie in `V`, the
-- squared regret sum is at most `dim V / 2` times the information sum.
private lemma sq_sum_meanShift_le (h : Fin t → 𝒜 × 𝒴) {R : 𝒴 → ℝ} (hR : Measurable R) {c : ℝ}
    (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) (V : Submodule ℝ (𝒜 → ℝ))
    (hV : ∀ b, 0 < posteriorProb P Astar A Y t h b →
      (fun a => ∫ y, R y ∂posteriorCondOutcomeLaw P Astar A Y t h a b) ∈ V) :
    (∑ a ∈ Finset.univ.filter (fun a => 0 < posteriorProb P Astar A Y t h a),
        posteriorProb P Astar A Y t h a * posteriorMeanShift P Astar A Y t R h a a) ^ 2 ≤
      finrank ℝ V / 2 *
        ∑ a ∈ Finset.univ.filter (fun a => 0 < posteriorProb P Astar A Y t h a),
          ∑ b ∈ Finset.univ.filter (fun b => 0 < posteriorProb P Astar A Y t h b),
            posteriorProb P Astar A Y t h a * posteriorProb P Astar A Y t h b *
              (klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
                (posteriorOutcomeLaw P Astar A Y t h a)).toReal := by
  set α := posteriorProb P Astar A Y t h with hα
  set Δ := posteriorMeanShift P Astar A Y t R h with hΔ
  have hα0 : ∀ a, 0 ≤ α a := fun a => measureReal_nonneg
  set mb : 𝒜 → 𝒜 → ℝ := fun b a => ∫ y, R y ∂posteriorCondOutcomeLaw P Astar A Y t h a b
    with hmb
  set m : 𝒜 → ℝ := fun a => ∫ y, R y ∂posteriorOutcomeLaw P Astar A Y t h a with hm
  -- the unconditioned posterior means lie in `V`
  have hmV : m ∈ V := by
    have : m = ∑ b, α b • mb b := by
      funext a
      simp only [hm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hmb]
      exact integral_posteriorOutcomeLaw_eq_sum h a hR hRc
    rw [this]
    refine Submodule.sum_mem _ fun b _ => ?_
    rcases eq_or_lt_of_le (hα0 b) with hb | hb
    · rw [← hb, zero_smul]; exact V.zero_mem
    · exact V.smul_mem _ (hV b hb)
  -- the columns of the scaled matrix of mean shifts
  let L : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ) := LinearMap.pi fun a => √(α a) • LinearMap.proj a
  set col : 𝒜 → 𝒜 → ℝ := fun b a => √(α a) * √(α b) * Δ a b with hcol
  have hcolW : ∀ b, col b ∈ V.map L := by
    intro b
    rcases eq_or_lt_of_le (hα0 b) with hb | hb
    · have : col b = 0 := by
        funext a
        simp [hcol, ← hb]
      rw [this]
      exact (V.map L).zero_mem
    · refine ⟨√(α b) • (mb b - m), V.smul_mem _ (V.sub_mem (hV b hb) hmV), ?_⟩
      funext a
      simp only [L, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hcol, hΔ, posteriorMeanShift, hmb, hm]
      ring
  have hfact := MathlibExt.LinearAlgebra.TraceSqLeRankFrobenius.sq_sum_diag_le_finrank_mul
    (V.map L) col hcolW
  have hrank : (finrank ℝ (V.map L) : ℝ) ≤ finrank ℝ V := by
    exact_mod_cast Submodule.finrank_map_le L V
  -- the trace is the regret sum
  have htrace : ∑ b, col b b =
      ∑ a ∈ Finset.univ.filter (fun a => 0 < α a), α a * Δ a a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hcol]
    rw [Real.mul_self_sqrt (hα0 b)]
    split_ifs with hb
    · rfl
    · rw [le_antisymm (not_lt.1 hb) (hα0 b), zero_mul]
  -- the squared Frobenius norm is at most half the information sum
  have hfrob : ∑ b, ∑ a, col b a ^ 2 ≤
      (∑ a ∈ Finset.univ.filter (fun a => 0 < α a),
        ∑ b ∈ Finset.univ.filter (fun b => 0 < α b),
          α a * α b * (klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
            (posteriorOutcomeLaw P Astar A Y t h a)).toReal) / 2 := by
    rw [Finset.sum_comm, Finset.sum_div]
    rw [← Finset.sum_filter_of_ne (p := fun a => 0 < α a) fun a _ hne => ?_]
    · refine Finset.sum_le_sum fun a ha => ?_
      have ha' : 0 < α a := (Finset.mem_filter.1 ha).2
      rw [Finset.sum_div, ← Finset.sum_filter_of_ne (p := fun b => 0 < α b) fun b _ hne => ?_]
      · refine Finset.sum_le_sum fun b hb => ?_
        have hb' : 0 < α b := (Finset.mem_filter.1 hb).2
        have := cond_isProbabilityMeasure (μ := posteriorJointLaw P Astar A Y t h)
          (s := {x | x.2.1 = b}) (ENNReal.toReal_pos_iff.1 hb').1.ne'
        have : IsProbabilityMeasure (posteriorCondOutcomeLaw P Astar A Y t h a b) := by
          unfold posteriorCondOutcomeLaw; infer_instance
        have hD := sq_integral_sub_integral_le
          (klDiv_posteriorCondOutcomeLaw_ne_top P Astar A Y t h a hb') hR hRc
        simp only [hcol]
        calc (√(α a) * √(α b) * Δ a b) ^ 2 = α a * α b * Δ a b ^ 2 := by
              rw [mul_pow, mul_pow, sq_sqrt (hα0 a), sq_sqrt (hα0 b)]
          _ ≤ α a * α b * ((klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
                (posteriorOutcomeLaw P Astar A Y t h a)).toReal / 2) :=
              mul_le_mul_of_nonneg_left hD (mul_nonneg (hα0 a) (hα0 b))
          _ = _ := by ring
      · by_contra hb
        apply hne
        simp only [hcol]
        rw [le_antisymm (not_lt.1 hb) (hα0 b), sqrt_zero]
        ring
    · by_contra ha
      apply hne
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [hcol]
      rw [le_antisymm (not_lt.1 ha) (hα0 a), sqrt_zero]
      ring
  rw [← htrace]
  calc (∑ b, col b b) ^ 2 ≤ finrank ℝ (V.map L) * ∑ b, ∑ a, col b a ^ 2 := hfact
    _ ≤ finrank ℝ V * ((∑ a ∈ Finset.univ.filter (fun a => 0 < α a),
          ∑ b ∈ Finset.univ.filter (fun b => 0 < α b),
            α a * α b * (klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
              (posteriorOutcomeLaw P Astar A Y t h a)).toReal) / 2) :=
        mul_le_mul hrank hfrob (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ =>
          sq_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **For a finite measure space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes, measurable optimal action, actions and outcomes, a round
$t$ that follows posterior sampling, a measurable reward $R$ with values in $[c, c + 1]$ and a
subspace $V$ of $\mathbb{R}^{\mathcal A}$ containing almost surely, at the history $H_t$ and for
every $b$ with posterior probability $\alpha_b > 0$, the vector $(\int R \, dQ_{a \mid b})_a$ of
posterior mean rewards given $A^* = b$: almost surely $\Gamma_t \le \dim V / 2$, where
$\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio of round $t$, with $\delta_t$ the
posterior expected reward gap and $g_t$ the posterior information gain about the optimal action,
with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and
$\delta_t \ne 0$.** Let $(\Omega, P)$ be a finite measure space, $\mathcal A$ a finite nonempty set
of actions with measurable singletons, $\mathcal Y$ a nonempty standard Borel space of outcomes,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played and $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions; $H_t$ is the history before round $t$, and $R$ a measurable
reward with values in an interval $[c, c + 1]$. At a history $h$, $\alpha_b$ is the posterior
probability that $b$ is optimal and $Q_{a \mid b}$ the posterior law of $Y_{t,a}$ given $A^* = b$;
$\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio, with $\delta_t$ the posterior
expected reward gap and $g_t$ the posterior information gain about $A^*$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.5, the proof of Proposition 5, in
substance. Derived here: the statement for a subspace of posterior mean rewards. -/
theorem posteriorInfoRatio_le_finrank_div_two (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s))
    (hTS : IsPosteriorSampling P Astar A Y t) {R : 𝒴 → ℝ} (hR : Measurable R) {c : ℝ}
    (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) (V : Submodule ℝ (𝒜 → ℝ))
    (hV : ∀ᵐ ω ∂P, ∀ b, 0 < posteriorProb P Astar A Y t (history A Y t ω) b →
      (fun a => ∫ y, R y ∂posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) a b) ∈ V) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (finrank ℝ V / 2) := by
  have hRb : ∀ y, |R y| ≤ |c| + 1 := fun y => by
    rw [abs_le]
    constructor <;> linarith [(hRc y).1, (hRc y).2, abs_nonneg c, neg_abs_le c, le_abs_self c]
  filter_upwards [posteriorGap_ae_eq_sum hAstar hA hY hTS hR hRb,
    posteriorInfoGain_ae_eq_sum_posteriorMutualInfo hAstar hA hY hTS, hV] with ω hδ hg hv
  have key := sq_sum_meanShift_le (history A Y t ω) hR hRc V hv
  rw [← hδ, ← hg.2] at key
  unfold posteriorInfoRatio
  have hr : (0 : ℝ) ≤ finrank ℝ V / 2 := by positivity
  split_ifs with hpos hzero
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hpos]
    exact key
  · exact zero_le
  · exfalso
    apply hzero
    have : posteriorGap P Astar A Y R t ω ^ 2 ≤ 0 :=
      key.trans (mul_nonpos_of_nonneg_of_nonpos hr (not_lt.1 hpos))
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))

/-- **For a finite measure space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes, measurable optimal action, actions and outcomes, a round
$t$ that follows posterior sampling and a measurable reward $R$ with values in $[c, c + 1]$, almost
surely $\Gamma_t \le K / 2$, where $K$ is the number of actions and $\Gamma_t = \delta_t^2 / g_t$ is
the posterior information ratio of round $t$, with $\delta_t$ the posterior expected reward gap and
$g_t$ the posterior information gain about the optimal action, with the value $0$ when $g_t \le 0$
and $\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and $\delta_t \ne 0$.** Let $(\Omega, P)$
be a finite measure space, $\mathcal A$ a finite nonempty set of actions with measurable singletons,
$\mathcal Y$ a nonempty standard Borel space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal
action and, for each round $t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions; $H_t$ is the
history before round $t$, and $R$ a measurable reward with values in an interval $[c, c + 1]$. At a
history $h$, $\alpha_b$ is the posterior probability that $b$ is optimal and $Q_{a \mid b}$ the
posterior law of $Y_{t,a}$ given $A^* = b$; $\Gamma_t = \delta_t^2 / g_t$ is the posterior
information ratio, with $\delta_t$ the posterior expected reward gap and $g_t$ the posterior
information gain about $A^*$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.3, Proposition 3, in substance. -/
theorem posteriorInfoRatio_le_card_div_two (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s))
    (hTS : IsPosteriorSampling P Astar A Y t) {R : 𝒴 → ℝ} (hR : Measurable R) {c : ℝ}
    (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (Fintype.card 𝒜 / 2) := by
  have h := posteriorInfoRatio_le_finrank_div_two hAstar hA hY hTS hR hRc ⊤
    (Eventually.of_forall fun _ _ _ => Submodule.mem_top)
  rwa [finrank_top, Module.finrank_fintype_fun_eq_card] at h

/-- **For a finite measure space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes, measurable optimal action, actions and outcomes, a round
$t$ that follows posterior sampling, a measurable reward $R$ with values in $[c, c + 1]$ and
features $x_a \in \mathbb{R}^d$ of the actions such that almost surely, at the history $H_t$ and for
every $b$ with posterior probability $\alpha_b > 0$, some $\theta \in \mathbb{R}^d$ gives
$\int R \, dQ_{a \mid b} = \langle x_a, \theta \rangle$ for every action $a$, with $Q_{a \mid b}$
the posterior law of the outcome of $a$ given $A^* = b$: almost surely $\Gamma_t \le d / 2$, where
$\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio of round $t$, with $\delta_t$ the
posterior expected reward gap and $g_t$ the posterior information gain about the optimal action,
with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and
$\delta_t \ne 0$.** Let $(\Omega, P)$ be a finite measure space, $\mathcal A$ a finite nonempty set
of actions with measurable singletons, $\mathcal Y$ a nonempty standard Borel space of outcomes,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played and $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions; $H_t$ is the history before round $t$, and $R$ a measurable
reward with values in an interval $[c, c + 1]$. At a history $h$, $\alpha_b$ is the posterior
probability that $b$ is optimal and $Q_{a \mid b}$ the posterior law of $Y_{t,a}$ given $A^* = b$;
$\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio, with $\delta_t$ the posterior
expected reward gap and $g_t$ the posterior information gain about $A^*$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.5, Proposition 5, in substance. Derived
here: the statement with linear posterior mean rewards. -/
theorem posteriorInfoRatio_le_dim_div_two (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s))
    (hTS : IsPosteriorSampling P Astar A Y t) {R : 𝒴 → ℝ} (hR : Measurable R) {c : ℝ}
    (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) {d : ℕ} (feat : 𝒜 → EuclideanSpace ℝ (Fin d))
    (hlin : ∀ᵐ ω ∂P, ∀ b, 0 < posteriorProb P Astar A Y t (history A Y t ω) b →
      ∃ θ : EuclideanSpace ℝ (Fin d), ∀ a, ∫ y, R y ∂posteriorCondOutcomeLaw P Astar A Y t
        (history A Y t ω) a b = inner ℝ (feat a) θ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (d / 2) := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (𝒜 → ℝ) :=
    LinearMap.pi fun a => (innerₛₗ ℝ (feat a))
  have h := posteriorInfoRatio_le_finrank_div_two hAstar hA hY hTS hR hRc (LinearMap.range L)
    (hlin.mono fun ω hh b hb => by
      obtain ⟨θ, hθ⟩ := hh b hb
      exact ⟨θ, funext fun a => (hθ a).symm⟩)
  filter_upwards [h] with ω hω
  refine hω.trans (ENNReal.ofReal_le_ofReal ?_)
  have : (finrank ℝ (LinearMap.range L) : ℝ) ≤ d := by
    have := LinearMap.finrank_range_le L
    rw [finrank_euclideanSpace_fin] at this
    exact_mod_cast this
  linarith

end Cslib.MachineLearning.PosteriorInformationRatio
