/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.InformationRatioRankBound
public import CSLibExt.MachineLearning.Bandit.FreshRandomization

/-!
# The information ratio bound for linear bandits

On a probability space, let $\mathcal A$ be a finite nonempty action set with measurable singletons,
$\mathcal Y$ a nonempty standard Borel outcome space, and let outcomes, fresh randomizations, and a
reward $R$ with values in $[c,c+1]$ be measurable; $\mathcal F_t$ is the $\sigma$-algebra generated
by the history before round $t$. Suppose $p^*$ is a measurable random model in a measurable space
$\mathfrak M$, the optimal action $A^*$ is measurable with respect to $p^*$, the mean functions
$m_a : \mathfrak M \to \mathbb R$ are measurable and uniformly bounded,
$E[R(Y_{t,a})\mid\mathcal F_t\vee\sigma(p^*)]=m_a(p^*)$ almost surely, and for every model $p$ some
$\theta_p\in\mathbb R^d$ gives $m_a(p)=\langle x_a,\theta_p\rangle$ for every action $a$, with
features $x_a \in \mathbb R^d$. Then Thompson sampling with fresh randomization satisfies

$$\Gamma_t \le \frac{d}{2} \quad \text{almost surely, for every round } t,$$

where $\Gamma_t=\delta_t^2/g_t$, $\delta_t$ is the posterior expected reward gap and $g_t$ is the
posterior information gain about $A^*$, with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and
the value $\infty$ when $g_t \le 0$ and $\delta_t \ne 0$. Labeling $K$ actions by the standard basis
vectors of $\mathbb R^K$ gives $\Gamma_t\le K/2$ without independence between the actions.

**Proof.** By the tower property, $\alpha_b \int R \, dQ_{a \mid b}$ at the history is the
conditional expectation of $R(Y_{t,a}) \mathbf 1_{A^* = b}$ given $\mathcal F_t$, hence that of
$m_a(p^*) \mathbf 1_{A^* = b}$. Every linear form that vanishes on the subspace
$V = \{(\langle x_a, \theta \rangle)_a : \theta \in \mathbb{R}^d\}$ commutes with the conditional
expectation and kills $(m_a(p^*))_a$. So almost surely the posterior mean rewards given each
likely optimal action lie in $V$, and the posterior linear-mean bound applies with
$\dim V \le d$. No measurability of $p \mapsto \theta_p$ is needed.

* `IsLinearMeanModel`: the model, an assumption on conditional means.
* `IsLinearMeanModel.posteriorInfoRatio_le`: the bound under posterior sampling.
* `IsThompsonSampling.posteriorInfoRatio_le_dim_div_two`,
  `IsThompsonSampling.posteriorInfoRatio_le_card_div_two`: the bounds for Thompson sampling.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), Section 6.5, Proposition 5, in substance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Module CSLibExt.MachineLearning.OnlineToBatch
open scoped ENNReal

namespace Cslib.MachineLearning.PosteriorInformationRatio

variable {Ω 𝒜 𝒴 𝔐 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
  [MeasurableSpace 𝔐] [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜]
  [StandardBorelSpace 𝒴] [Nonempty 𝒴] {P : Measure Ω} [IsFiniteMeasure P] {Astar : Ω → 𝒜}
  {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {t : ℕ}

-- The conditional expectation of the reward of `a` on the event `A* = b`, given the history, is
-- the posterior probability of `b` times the posterior mean reward of `a` given `b`.
private lemma condExp_reward_indicator (hAstar : Measurable Astar) (hA : ∀ s, Measurable (A s))
    (hY : ∀ s, Measurable (Y s)) {R : 𝒴 → ℝ} (hR : Measurable R) {C : ℝ}
    (hRC : ∀ y, |R y| ≤ C) (a b : 𝒜) :
    P[fun ω => R (Y t ω a) * (Astar ⁻¹' {b}).indicator 1 ω |
        MeasurableSpace.comap (history A Y t) inferInstance] =ᵐ[P]
      fun ω => posteriorProb P Astar A Y t (history A Y t ω) b *
        ∫ y, R y ∂posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) a b := by
  have hH := measurable_history hA hY t
  have hY' : Measurable fun ω => (A t ω, Astar ω, Y t ω) := (hA t).prodMk (hAstar.prodMk (hY t))
  have hS : MeasurableSet {x : 𝒜 × 𝒜 × (𝒜 → 𝒴) | x.2.1 = b} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton b)
  have hev : Measurable fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => x.2.2 a :=
    (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)
  set f : 𝒜 × 𝒜 × (𝒜 → 𝒴) → ℝ :=
    {x | x.2.1 = b}.indicator fun x => R (x.2.2 a) with hfdef
  have hf : Measurable f := (hR.comp hev).indicator hS
  have hcomp : (fun ω => R (Y t ω a) * (Astar ⁻¹' {b}).indicator 1 ω) =
      fun ω => f (A t ω, Astar ω, Y t ω) := by
    funext ω
    by_cases hb : Astar ω = b <;> simp [hfdef, Set.indicator, hb]
  have hint : Integrable (fun ω => f (A t ω, Astar ω, Y t ω)) P := by
    refine Integrable.of_bound (C := C) (hf.comp hY').aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases hb : Astar ω = b
    · simpa [hfdef, Set.indicator, hb] using hRC _
    · rw [show f (A t ω, Astar ω, Y t ω) = 0 by simp [hfdef, hb], abs_zero]
      exact (abs_nonneg _).trans (hRC (Y t ω a))
  rw [hcomp]
  filter_upwards [condExp_ae_eq_integral_condDistrib (μ := P) hH hY'.aemeasurable
    hf.stronglyMeasurable hint] with ω hω
  rw [hω]
  set L := posteriorJointLaw P Astar A Y t (history A Y t ω) with hL
  change ∫ x, f x ∂L = _
  rw [hfdef, integral_indicator hS, posteriorCondOutcomeLaw,
    integral_map hev.aemeasurable hR.stronglyMeasurable.aestronglyMeasurable, posteriorProb]
  rcases eq_or_ne (L {x | x.2.1 = b}) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, measureReal_def, h0,
      ENNReal.toReal_zero, zero_mul]
  · rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.toReal_inv, measureReal_def, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2
        ⟨h0, measure_ne_top _ _⟩), one_mul]

variable (P Astar A Y) in
/-- **A model with linear mean rewards, a conditional-mean assumption.** Let $(\Omega, P)$ be a
finite measure space, $\mathcal A$ a finite nonempty set of actions with measurable singletons,
$\mathcal Y$ a nonempty standard Borel space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal
action and, for each round $t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions; $H_t$ is the
history before round $t$, $\mathcal F_t$ its $\sigma$-algebra, and $\Gamma_t = \delta_t^2 / g_t$ the
posterior information ratio, with $\delta_t$ the posterior expected reward gap and $g_t$ the
posterior information gain about $A^*$. The model is $p^* : \Omega \to \mathfrak M$, with mean
rewards $m_a : \mathfrak M \to \mathbb{R}$ and features $x_a \in \mathbb{R}^d$ of the actions. The
model has linear mean rewards when $p^*$ is measurable, $A^*$ is a measurable function of $p^*$,
each $m_a$ is measurable, the $m_a$ are bounded,
$E[R(Y_{t,a}) \mid \mathcal F_t \vee \sigma(p^*)] = m_a(p^*)$ almost surely for every round $t$ and
action $a$, and for every $p$ some $\theta_p \in \mathbb{R}^d$ gives
$m_a(p) = \langle x_a, \theta_p \rangle$ for every $a$. This is an assumption on conditional means,
not on outcome laws: it asks only that, given the history and the model, the reward of each outcome
have conditional mean $m_a(p^*)$. In the model of Russo and Van Roy, $p^*$ is an outcome law and the
outcomes of a round are independent of the past given $p^*$, with means $m_a(p^*)$; that model
satisfies the assumption.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 2 and Section 6.5, in substance.
Introduced here, as notation: this definition. -/
structure IsLinearMeanModel {d : ℕ} (R : 𝒴 → ℝ) (pstar : Ω → 𝔐) (m : 𝒜 → 𝔐 → ℝ)
    (x : 𝒜 → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The model is measurable. -/
  measurable_model : Measurable pstar
  /-- The optimal action is a measurable function of the model. -/
  measurable_optimal : Measurable[MeasurableSpace.comap pstar inferInstance] Astar
  /-- Each mean reward is measurable in the model. -/
  measurable_mean : ∀ a, Measurable (m a)
  /-- The mean rewards are bounded. -/
  bounded_mean : ∃ C, ∀ a p, |m a p| ≤ C
  /-- Given the history and the model, the mean reward of each action is its mean under the
  model. -/
  condExp_reward : ∀ t a, P[fun ω => R (Y t ω a) | pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t ⊔
    MeasurableSpace.comap pstar inferInstance] =ᵐ[P] fun ω => m a (pstar ω)
  /-- For every model, the mean rewards are linear in the features of the actions. -/
  linear : ∀ p, ∃ θ : EuclideanSpace ℝ (Fin d), ∀ a, m a p = inner ℝ (x a) θ

omit [Fintype 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
-- Under the model, the reward of `a` on the event `A* = b` can be replaced by the mean reward of
-- `a` under the model in the conditional expectation given the history.
private lemma condExp_reward_indicator_eq_mean [Countable 𝒜] {d : ℕ} {R : 𝒴 → ℝ} {pstar : Ω → 𝔐}
    {m : 𝒜 → 𝔐 → ℝ} {x : 𝒜 → EuclideanSpace ℝ (Fin d)}
    (hM : IsLinearMeanModel P Astar A Y R pstar m x) (hA : ∀ s, Measurable (A s))
    (hY : ∀ s, Measurable (Y s)) (hR : Measurable R) {C : ℝ} (hRC : ∀ y, |R y| ≤ C) (a b : 𝒜) :
    P[fun ω => R (Y t ω a) * (Astar ⁻¹' {b}).indicator 1 ω |
        MeasurableSpace.comap (history A Y t) inferInstance] =ᵐ[P]
      P[fun ω => m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω |
        MeasurableSpace.comap (history A Y t) inferInstance] := by
  have hev : Measurable fun ω => R (Y t ω a) := hR.comp ((measurable_pi_apply a).comp (hY t))
  have hf : Integrable (fun ω => R (Y t ω a)) P :=
    Integrable.of_bound (C := C) hev.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hRC _)
  have hG : pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t ⊔
      MeasurableSpace.comap pstar inferInstance ≤ mΩ :=
    sup_le (pastSigma_le (measurable_obs hA hY) t) hM.measurable_model.comap_le
  have hHG : MeasurableSpace.comap (history A Y t) inferInstance ≤
      pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t ⊔
        MeasurableSpace.comap pstar inferInstance := by
    rw [← pastSigma_eq_comap_history]
    exact le_sup_left
  have hgm : StronglyMeasurable[pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t ⊔
      MeasurableSpace.comap pstar inferInstance] ((Astar ⁻¹' {b}).indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator
      ((hM.measurable_optimal.mono le_sup_right le_rfl) (measurableSet_singleton b))
  have hfg : Integrable ((fun ω => R (Y t ω a)) * (Astar ⁻¹' {b}).indicator 1) P := by
    refine Integrable.of_bound (C := C) (hev.aestronglyMeasurable.mul
      (hgm.mono hG).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    by_cases hb : Astar ω = b
    · simpa [Set.indicator, hb] using hRC _
    · rw [Set.indicator_of_notMem (by simpa using hb), abs_zero, mul_zero]
      exact (abs_nonneg _).trans (hRC (Y t ω a))
  have h1 := (condExp_condExp_of_le (μ := P) (f := (fun ω => R (Y t ω a)) *
    (Astar ⁻¹' {b}).indicator 1) hHG hG).symm
  have h2 : P[(fun ω => R (Y t ω a)) * (Astar ⁻¹' {b}).indicator 1 |
      pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t ⊔
        MeasurableSpace.comap pstar inferInstance] =ᵐ[P]
      (fun ω => m a (pstar ω)) * (Astar ⁻¹' {b}).indicator 1 :=
    (condExp_mul_of_stronglyMeasurable_right hgm hfg hf).trans
      ((hM.condExp_reward t a).mul (EventuallyEq.refl _ _))
  exact h1.trans (condExp_congr_ae h2)

/-- **For a finite measure space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes, a model with linear mean rewards in $\mathbb{R}^d$,
measurable actions and outcomes, a round $t$ that follows posterior sampling and a measurable reward
$R$ with values in $[c, c + 1]$: almost surely $\Gamma_t \le d / 2$, where
$\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio of round $t$, with $\delta_t$ the
posterior expected reward gap and $g_t$ the posterior information gain about the optimal action,
with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and
$\delta_t \ne 0$.** Let $(\Omega, P)$ be a finite measure space, $\mathcal A$ a finite nonempty set
of actions with measurable singletons, $\mathcal Y$ a nonempty standard Borel space of outcomes,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played and $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions; $H_t$ is the history before round $t$, $\mathcal F_t$ its
$\sigma$-algebra, and $\Gamma_t = \delta_t^2 / g_t$ the posterior information ratio, with $\delta_t$
the posterior expected reward gap and $g_t$ the posterior information gain about $A^*$. The model is
$p^* : \Omega \to \mathfrak M$, with mean rewards $m_a : \mathfrak M \to \mathbb{R}$ and features
$x_a \in \mathbb{R}^d$ of the actions.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.5, Proposition 5 and its proof, in
substance. -/
theorem IsLinearMeanModel.posteriorInfoRatio_le {d : ℕ} {R : 𝒴 → ℝ} {pstar : Ω → 𝔐}
    {m : 𝒜 → 𝔐 → ℝ} {x : 𝒜 → EuclideanSpace ℝ (Fin d)}
    (hM : IsLinearMeanModel P Astar A Y R pstar m x)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s))
    (hTS : IsPosteriorSampling P Astar A Y t) (hR : Measurable R) {c : ℝ}
    (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (d / 2) := by
  classical
  have hAstar : Measurable Astar :=
    hM.measurable_optimal.mono hM.measurable_model.comap_le le_rfl
  have hRC : ∀ y, |R y| ≤ |c| + 1 := fun y => by
    rw [abs_le]
    constructor <;> linarith [(hRc y).1, (hRc y).2, abs_nonneg c, neg_abs_le c, le_abs_self c]
  obtain ⟨Cm, hCm⟩ := hM.bounded_mean
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (𝒜 → ℝ) := LinearMap.pi fun a => innerₛₗ ℝ (x a)
  -- coordinates of the quotient by the range of `L`
  let bQ := Module.finBasis ℝ ((𝒜 → ℝ) ⧸ LinearMap.range L)
  let cf : Fin (finrank ℝ ((𝒜 → ℝ) ⧸ LinearMap.range L)) → 𝒜 → ℝ :=
    fun k a => bQ.coord k ((LinearMap.range L).mkQ fun j => if a = j then 1 else 0)
  have hcf : ∀ k (v : 𝒜 → ℝ), ∑ a, cf k a * v a = bQ.coord k ((LinearMap.range L).mkQ v) := by
    intro k v
    conv_rhs => rw [pi_eq_sum_univ v]
    simp only [map_sum, map_smul, smul_eq_mul, cf]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hzero : ∀ k p, ∑ a, cf k a * m a p = 0 := by
    intro k p
    obtain ⟨θ, hθ⟩ := hM.linear p
    have hmem : (fun a => m a p) ∈ LinearMap.range L := ⟨θ, funext fun a => (hθ a).symm⟩
    rw [hcf k (fun a => m a p)]
    change bQ.coord k (Submodule.Quotient.mk (fun a => m a p)) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).2 hmem, map_zero]
  -- each coordinate of the scaled posterior mean rewards vanishes almost surely
  have hb : ∀ k b, ∀ᵐ ω ∂P, ∑ a, cf k a * (posteriorProb P Astar A Y t (history A Y t ω) b *
      ∫ y, R y ∂posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) a b) = 0 := by
    intro k b
    have hg : ∀ a, Integrable (fun ω => m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω) P :=
      fun a => Integrable.of_bound (C := Cm)
        ((((hM.measurable_mean a).comp hM.measurable_model).mul
          (measurable_const.indicator (hAstar (measurableSet_singleton b)))).aestronglyMeasurable)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hb : Astar ω = b
          · simpa [Set.indicator, hb] using hCm a (pstar ω)
          · rw [Set.indicator_of_notMem (by simpa using hb), abs_zero, mul_zero]
            exact (abs_nonneg _).trans (hCm a (pstar ω)))
    have hfun : (fun ω => ∑ a, cf k a * (m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω)) = 0 := by
      funext ω
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hzero, zero_mul, Pi.zero_apply]
    have hlin : P[fun ω => ∑ a, cf k a * (m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω) |
        MeasurableSpace.comap (history A Y t) inferInstance] =ᵐ[P] fun ω => ∑ a, cf k a *
          P[fun ω => m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω |
            MeasurableSpace.comap (history A Y t) inferInstance] ω := by
      have h := condExp_finsetSum (μ := P) (s := Finset.univ)
        (f := fun a => cf k a • fun ω => m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω)
        (fun a _ => (hg a).smul (cf k a)) (MeasurableSpace.comap (history A Y t) inferInstance)
      have h' : ∀ a, P[cf k a • (fun ω => m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω) |
          MeasurableSpace.comap (history A Y t) inferInstance] =ᵐ[P]
          cf k a • P[fun ω => m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω |
            MeasurableSpace.comap (history A Y t) inferInstance] := fun a => condExp_smul _ _ _
      filter_upwards [h, ae_all_iff.2 h'] with ω e1 e2
      have e0 : (fun ω => ∑ a, cf k a * (m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω)) =
          ∑ a, cf k a • fun ω => m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω := by
        funext ω
        simp [Finset.sum_apply]
      rw [e0, e1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [e2 a]; rfl
    filter_upwards [hlin, ae_all_iff.2 fun a => condExp_reward_indicator_eq_mean (t := t) hM hA hY
      hR hRC a b, ae_all_iff.2 fun a => condExp_reward_indicator (t := t) hAstar hA hY hR hRC a b]
      with ω e1 e2 e3
    have e4 : P[fun ω => ∑ a, cf k a * (m a (pstar ω) * (Astar ⁻¹' {b}).indicator 1 ω) |
        MeasurableSpace.comap (history A Y t) inferInstance] ω = 0 := by
      rw [hfun, condExp_zero, Pi.zero_apply]
    rw [← e4, e1]
    exact Finset.sum_congr rfl fun a _ => by rw [← e3 a, e2 a]
  have hV : ∀ᵐ ω ∂P, ∀ b, 0 < posteriorProb P Astar A Y t (history A Y t ω) b →
      (fun a => ∫ y, R y ∂posteriorCondOutcomeLaw P Astar A Y t (history A Y t ω) a b) ∈
        LinearMap.range L := by
    filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun b => hb k b] with ω hω b hpos
    rw [← Submodule.Quotient.mk_eq_zero]
    refine bQ.ext_elem fun k => ?_
    have h := hω k b
    simp_rw [mul_left_comm (cf k _)] at h
    rw [← Finset.mul_sum, hcf] at h
    rw [map_zero, Finsupp.zero_apply, ← Basis.coord_apply]
    exact (mul_eq_zero.1 h).resolve_left hpos.ne'
  refine posteriorInfoRatio_le_dim_div_two hAstar hA hY hTS hR hRc x ?_
  filter_upwards [hV] with ω hω b hb
  rcases hω b hb with ⟨θ, hθ⟩
  exact ⟨θ, fun a => (congrFun hθ a).symm⟩

omit [IsFiniteMeasure P] in
/-- **For a probability space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes, Thompson sampling with fresh randomization, a model with
linear mean rewards in $\mathbb{R}^d$, measurable outcomes and randomizations and a measurable
reward $R$ with values in $[c, c + 1]$: almost surely $\Gamma_t \le d / 2$ in every round $t$, where
$\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio of round $t$, with $\delta_t$ the
posterior expected reward gap and $g_t$ the posterior information gain about the optimal action,
with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and
$\delta_t \ne 0$.** Let $(\Omega, P)$ be a probability space, $\mathcal A$ a finite nonempty set of
actions with measurable singletons, $\mathcal Y$ a nonempty standard Borel space of outcomes,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played and $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions; $H_t$ is the history before round $t$, $\mathcal F_t$ its
$\sigma$-algebra, and $\Gamma_t = \delta_t^2 / g_t$ the posterior information ratio, with $\delta_t$
the posterior expected reward gap and $g_t$ the posterior information gain about $A^*$. The model is
$p^* : \Omega \to \mathfrak M$, with mean rewards $m_a : \mathfrak M \to \mathbb{R}$ and features
$x_a \in \mathbb{R}^d$ of the actions.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.5, Proposition 5, in substance. -/
theorem IsThompsonSampling.posteriorInfoRatio_le_dim_div_two {𝒰 : Type*} [MeasurableSpace 𝒰]
    [IsProbabilityMeasure P] {U : ℕ → Ω → 𝒰} {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} {d : ℕ}
    {R : 𝒴 → ℝ} {pstar : Ω → 𝔐} {m : 𝒜 → 𝔐 → ℝ} {x : 𝒜 → EuclideanSpace ℝ (Fin d)}
    (hTS : IsThompsonSampling P Astar A Y U φ) (hM : IsLinearMeanModel P Astar A Y R pstar m x)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s))
    (hR : Measurable R) {c : ℝ} (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (d / 2) :=
  hM.posteriorInfoRatio_le (hTS.1.measurable_action hY hU) hY
    (hTS.isPosteriorSampling
      (hM.measurable_optimal.mono hM.measurable_model.comap_le le_rfl) hY hU t) hR hRc

omit [IsFiniteMeasure P] in
/-- **For a probability space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes, Thompson sampling with fresh randomization, measurable
optimal action, outcomes and randomizations and a measurable reward $R$ with values in $[c, c + 1]$:
almost surely $\Gamma_t \le K / 2$ in every round $t$, where $K$ is the number of actions and
$\Gamma_t = \delta_t^2 / g_t$ is the posterior information ratio of round $t$, with $\delta_t$ the
posterior expected reward gap and $g_t$ the posterior information gain about the optimal action,
with the value $0$ when $g_t \le 0$ and $\delta_t = 0$ and the value $\infty$ when $g_t \le 0$ and
$\delta_t \ne 0$.** Let $(\Omega, P)$ be a probability space, $\mathcal A$ a finite nonempty set of
actions with measurable singletons, $\mathcal Y$ a nonempty standard Borel space of outcomes,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played and $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions; $H_t$ is the history before round $t$, $\mathcal F_t$ its
$\sigma$-algebra, and $\Gamma_t = \delta_t^2 / g_t$ the posterior information ratio, with $\delta_t$
the posterior expected reward gap and $g_t$ the posterior information gain about $A^*$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), §6.5, Proposition 5, pp. 18–19 and §6.3,
Proposition 3, p. 16, in substance. -/
theorem IsThompsonSampling.posteriorInfoRatio_le_card_div_two {𝒰 : Type*} [MeasurableSpace 𝒰]
    [IsProbabilityMeasure P] {U : ℕ → Ω → 𝒰} {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜}
    {R : 𝒴 → ℝ} (hTS : IsThompsonSampling P Astar A Y U φ) (hAstar : Measurable Astar)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) (hR : Measurable R) {c : ℝ}
    (hRc : ∀ y, R y ∈ Set.Icc c (c + 1)) (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (Fintype.card 𝒜 / 2) :=
  Cslib.MachineLearning.PosteriorInformationRatio.posteriorInfoRatio_le_card_div_two hAstar
    (hTS.1.measurable_action hY hU) hY (hTS.isPosteriorSampling hAstar hY hU t) hR hRc

end Cslib.MachineLearning.PosteriorInformationRatio
