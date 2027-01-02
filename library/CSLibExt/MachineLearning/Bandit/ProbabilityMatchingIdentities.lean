/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.FreshRandomization
public import CSLibExt.MachineLearning.Bandit.ObservationDivergenceSplit
public import MathlibExt.InformationTheory.CapacityKLRadius
public import MathlibExt.InformationTheory.KLDivBoundedDensity

/-!
# Information identities for Thompson sampling

On a finite measure space, let $\mathcal A$ be a finite nonempty set of actions with measurable
singletons and $\mathcal Y$ a nonempty standard Borel space of outcomes, and let the optimal action
$A^*$, the actions $A_t$ and the outcome vectors $Y_t$ be measurable. In a round $t$ that follows
posterior sampling, where for almost every history the action played is independent of $(A^*, Y_t)$
under the posterior law and has the posterior law of $A^*$, and hence on a probability space under
Thompson sampling with measurable fresh randomizations, the posterior information gain $g_t$ about
$A^*$ is almost surely a weighted sum of posterior mutual informations $I_t$, and a double sum of
Kullback–Leibler divergences $D$ of posterior predictive laws: with $\alpha_a = P_t(A^* = a)$ the
posterior probability that $a$ is optimal, $S = \{a : \alpha_a > 0\}$, and $Q_a$ and $Q_{a \mid b}$
the posterior laws of the outcome $Y_{t,a}$ of action $a$, unconditioned and given $A^* = b$,

$$g_t = \sum_{a \in S} \alpha_a I_t(A^*; Y_{t,a})
  = \sum_{a, b \in S} \alpha_a \alpha_b D(Q_{a \mid b} \,\|\, Q_a).$$

With the regret identity and the mixture formula of `PosteriorLaws`, these are the posterior regret
and information identities of Thompson sampling.

**Setting.** As in `PosteriorLaws`. The mutual information $I_t(A^*; Y_{t,a})$ is the mutual
information of `CapacityKLRadius`, the divergence of the joint law from the product of the
marginals. Here it is taken for the input law $\alpha$ of $A^*$ and the kernel
$b \mapsto Q_{a \mid b}$ (any law for $b \notin S$, where it does not matter). Its joint law is the
posterior law of $(A^*, Y_{t,a})$, and its output law is $Q_a$.

* `klDiv_posteriorCondOutcomeLaw_ne_top`: the divergences are finite, by the mixture formula.
* `ObservationDivergenceSplit` splits the divergence of the observation over the action played.
* `posteriorCondOutcomeKernel`, `posteriorOptimalLaw`, `posteriorMutualInfo`: the mutual
  information, with its joint and output laws (`compProd_posteriorCondOutcomeKernel`,
  `comp_posteriorCondOutcomeKernel`).
* `posteriorMutualInfo_eq_sum`: its form as a sum of divergences, from the expected divergence of
  the rows from the output law in `CapacityKLRadius`.
* `posteriorInfoGain_ae_eq_sum_posteriorMutualInfo`: the information identity under posterior
  sampling; `IsThompsonSampling.posteriorInfoGain_ae_eq_sum_posteriorMutualInfo`: the same under
  Thompson sampling with fresh randomization.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), Section 6.1, Proposition 2, and Section 3, Facts 5, 6 and
  8, in substance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter InformationTheory
open scoped ENNReal NNReal
open MathlibExt.InformationTheory.KLDivBoundedDensity

namespace Cslib.MachineLearning.PosteriorInformationRatio

section Bandit

variable {Ω 𝒜 𝒴 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
  [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  (P : Measure Ω) [IsFiniteMeasure P] (Astar : Ω → 𝒜) (A : ℕ → Ω → 𝒜) (Y : ℕ → Ω → 𝒜 → 𝒴)
  (t : ℕ)

/-- **For a finite measure space, a finite nonempty set of actions with measurable singletons and a
nonempty standard Borel space of outcomes, every posterior law $Q_a$ of the outcome $Y_{t,a}$ of an
action $a$ at a history is a probability measure.** Let $(\Omega, P)$ be a finite measure space,
$\mathcal A$ a finite nonempty set of actions with measurable singletons, $\mathcal Y$ a nonempty
standard Borel space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal action and, for each
round $t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions; round $t$ observes
$Z_t = (A_t, Y_{t, A_t})$ and $H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. The
posterior law $L_h$ at a history $h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$;
$\alpha_b = L_h(A^* = b)$, and $Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome
$Y_{t,a}$ and of $Y_{t,a}$ given $A^* = b$.

Source: derived here. -/
instance isProbabilityMeasure_posteriorOutcomeLaw (h : Fin t → 𝒜 × 𝒴) (a : 𝒜) :
    IsProbabilityMeasure (posteriorOutcomeLaw P Astar A Y t h a) := by
  unfold posteriorOutcomeLaw
  infer_instance

-- The law of a draw conditioned on an optimal action of positive probability is a probability.
private lemma isProbabilityMeasure_cond (h : Fin t → 𝒜 × 𝒴) {b : 𝒜}
    (hb : 0 < posteriorProb P Astar A Y t h b) :
    IsProbabilityMeasure ((posteriorJointLaw P Astar A Y t h)[|{x | x.2.1 = b}]) :=
  cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.1 hb).1.ne'

/-- **For a finite measure space, a finite nonempty set of actions with measurable singletons and a
nonempty standard Borel space of outcomes, an action $a$ and an optimal action $b$ with posterior
probability $\alpha_b > 0$ at a history $h$, the Kullback–Leibler divergence
$D(Q_{a \mid b} \,\|\, Q_a)$ of the posterior law of the outcome of $a$ given $A^* = b$ from its
posterior law is finite.** Let $(\Omega, P)$ be a finite measure space, $\mathcal A$ a finite
nonempty set of actions with measurable singletons, $\mathcal Y$ a nonempty standard Borel space of
outcomes, $A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played and $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions; round $t$ observes $Z_t = (A_t, Y_{t, A_t})$ and
$H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. The posterior law $L_h$ at a history
$h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$; $\alpha_b = L_h(A^* = b)$, and
$Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome $Y_{t,a}$ and of $Y_{t,a}$ given
$A^* = b$.

By the mixture formula $Q_a = \sum_{b'} \alpha_{b'} Q_{a \mid b'} \ge \alpha_b Q_{a \mid b}$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.1, in substance. -/
theorem klDiv_posteriorCondOutcomeLaw_ne_top (h : Fin t → 𝒜 × 𝒴) (a : 𝒜) {b : 𝒜}
    (hb : 0 < posteriorProb P Astar A Y t h b) :
    klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
      (posteriorOutcomeLaw P Astar A Y t h a) ≠ ∞ := by
  have := isProbabilityMeasure_cond P Astar A Y t h hb
  have : IsProbabilityMeasure (posteriorCondOutcomeLaw P Astar A Y t h a b) := by
    unfold posteriorCondOutcomeLaw; infer_instance
  refine klDiv_ne_top_of_smul_le (c := (posteriorProb P Astar A Y t h b).toNNReal)
    (Real.toNNReal_pos.2 hb) ?_
  rw [posteriorOutcomeLaw_eq_sum h a]
  exact Finset.single_le_sum (f := fun b => ENNReal.ofReal (posteriorProb P Astar A Y t h b) •
    posteriorCondOutcomeLaw P Astar A Y t h a b) (fun _ _ => Measure.zero_le _) (Finset.mem_univ b)

/-- **The posterior kernel of the outcome of an action given the optimal action.** Let $(\Omega, P)$
be a finite measure space, $\mathcal A$ a finite nonempty set of actions with measurable singletons,
$\mathcal Y$ a nonempty standard Borel space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal
action and, for each round $t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions; round $t$ observes
$Z_t = (A_t, Y_{t, A_t})$ and $H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. The
posterior law $L_h$ at a history $h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$;
$\alpha_b = L_h(A^* = b)$, and $Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome
$Y_{t,a}$ and of $Y_{t,a}$ given $A^* = b$. The kernel sends $b$ to $Q_{a \mid b}$ when
$\alpha_b > 0$ and to $Q_a$ otherwise.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.1, in substance. Introduced here, as
notation: this definition. -/
noncomputable def posteriorCondOutcomeKernel (h : Fin t → 𝒜 × 𝒴) (a : 𝒜) : Kernel 𝒜 𝒴 :=
  Kernel.ofFunOfCountable fun b =>
    if 0 < posteriorProb P Astar A Y t h b then posteriorCondOutcomeLaw P Astar A Y t h a b
    else posteriorOutcomeLaw P Astar A Y t h a

/-- **For a finite measure space, a finite nonempty set of actions with measurable singletons and a
nonempty standard Borel space of outcomes, the posterior kernel of the outcome of an action given
the optimal action is a Markov kernel at every history.** Let $(\Omega, P)$ be a finite measure
space, $\mathcal A$ a finite nonempty set of actions with measurable singletons, $\mathcal Y$ a
nonempty standard Borel space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal action and, for
each round $t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions; round $t$ observes
$Z_t = (A_t, Y_{t, A_t})$ and $H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. The
posterior law $L_h$ at a history $h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$;
$\alpha_b = L_h(A^* = b)$, and $Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome
$Y_{t,a}$ and of $Y_{t,a}$ given $A^* = b$.

Source: derived here. -/
instance isMarkovKernel_posteriorCondOutcomeKernel (h : Fin t → 𝒜 × 𝒴) (a : 𝒜) :
    IsMarkovKernel (posteriorCondOutcomeKernel P Astar A Y t h a) := by
  refine ⟨fun b => ?_⟩
  change IsProbabilityMeasure (if 0 < posteriorProb P Astar A Y t h b then _ else _)
  split_ifs with hb
  · have := isProbabilityMeasure_cond P Astar A Y t h hb
    unfold posteriorCondOutcomeLaw
    infer_instance
  · infer_instance

/-- **The posterior law of the optimal action.** Let $(\Omega, P)$ be a finite measure space,
$\mathcal A$ a finite nonempty set of actions with measurable singletons, $\mathcal Y$ a nonempty
standard Borel space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal action and, for each
round $t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions; round $t$ observes
$Z_t = (A_t, Y_{t, A_t})$ and $H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. The
posterior law $L_h$ at a history $h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$;
$\alpha_b = L_h(A^* = b)$, and $Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome
$Y_{t,a}$ and of $Y_{t,a}$ given $A^* = b$. The posterior law of $A^*$ at $h$ is the image of $L_h$
under $A^*$, the probability measure with masses $\alpha_b$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 3.1, in substance. Introduced here, as
notation: this definition. -/
noncomputable def posteriorOptimalLaw (h : Fin t → 𝒜 × 𝒴) : ProbabilityMeasure 𝒜 :=
  ⟨(posteriorJointLaw P Astar A Y t h).map fun x => x.2.1, inferInstance⟩

/-- **The posterior mutual information of the optimal action and the outcome of an action.** Let
$(\Omega, P)$ be a finite measure space, $\mathcal A$ a finite nonempty set of actions with
measurable singletons, $\mathcal Y$ a nonempty standard Borel space of outcomes,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played and $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions; round $t$ observes $Z_t = (A_t, Y_{t, A_t})$ and
$H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. The posterior law $L_h$ at a history
$h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$; $\alpha_b = L_h(A^* = b)$, and
$Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome $Y_{t,a}$ and of $Y_{t,a}$ given
$A^* = b$. The mutual information $I_t(A^*; Y_{t,a})$ at $h$ is the mutual information, in nats, of
the posterior law of $A^*$ and the posterior kernel of $Y_{t,a}$ given $A^*$: the divergence of the
posterior law of $(A^*, Y_{t,a})$ from the product of $\alpha$ and $Q_a$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.1, in substance. Introduced here, as
notation: this definition. -/
noncomputable def posteriorMutualInfo (h : Fin t → 𝒜 × 𝒴) (a : 𝒜) : ℝ≥0∞ :=
  KernelChannel.mutualInfoNats (posteriorCondOutcomeKernel P Astar A Y t h a)
    (posteriorOptimalLaw P Astar A Y t h)

/-- **For a finite measure space, a finite nonempty set of actions with measurable singletons and a
nonempty standard Borel space of outcomes, at every history $h$ and for every action $a$, the
posterior law of the optimal action composed with the posterior kernel of $Y_{t,a}$ given $A^*$ is
the posterior law of $(A^*, Y_{t,a})$.** Let $(\Omega, P)$ be a finite measure space, $\mathcal A$ a
finite nonempty set of actions with measurable singletons, $\mathcal Y$ a nonempty standard Borel
space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal action and, for each round
$t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions; round $t$ observes
$Z_t = (A_t, Y_{t, A_t})$ and $H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. The
posterior law $L_h$ at a history $h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$;
$\alpha_b = L_h(A^* = b)$, and $Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome
$Y_{t,a}$ and of $Y_{t,a}$ given $A^* = b$.

Source: derived here. -/
theorem compProd_posteriorCondOutcomeKernel (h : Fin t → 𝒜 × 𝒴) (a : 𝒜) :
    (posteriorOptimalLaw P Astar A Y t h : Measure 𝒜) ⊗ₘ
        posteriorCondOutcomeKernel P Astar A Y t h a =
      (posteriorJointLaw P Astar A Y t h).map fun x => (x.2.1, x.2.2 a) := by
  set L := posteriorJointLaw P Astar A Y t h with hL
  have h1 : Measurable fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => x.2.1 := measurable_fst.comp measurable_snd
  have hm : Measurable fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => x.2.2 a :=
    (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_fintype, Measure.map_apply (h1.prodMk hm) hs]
  conv_rhs => rw [← sum_meas_smul_cond_fiber h1 L]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hS : MeasurableSet {x : 𝒜 × 𝒜 × (𝒜 → 𝒴) | x.2.1 = b} := h1 (measurableSet_singleton b)
  have hP : (posteriorOptimalLaw P Astar A Y t h : Measure 𝒜) {b} = L {x | x.2.1 = b} :=
    Measure.map_apply h1 (measurableSet_singleton b)
  have hset : (fun x => x.2.1) ⁻¹' {b} ∩ (fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => (x.2.1, x.2.2 a)) ⁻¹' s =
      {x | x.2.1 = b} ∩ (fun x => x.2.2 a) ⁻¹' (Prod.mk b ⁻¹' s) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨rfl, hx⟩ <;> exact ⟨rfl, hx⟩
  rw [hP, cond_apply (h1 (measurableSet_singleton b)), hset]
  change (if 0 < posteriorProb P Astar A Y t h b then posteriorCondOutcomeLaw P Astar A Y t h a b
    else posteriorOutcomeLaw P Astar A Y t h a) (Prod.mk b ⁻¹' s) * L {x | x.2.1 = b} = _
  split_ifs with hb
  · rw [posteriorCondOutcomeLaw, Measure.map_apply hm (measurable_prodMk_left hs),
      cond_apply hS, mul_comm]
    rfl
  · have h0 : L {x | x.2.1 = b} = 0 := by
      have hz : posteriorProb P Astar A Y t h b = 0 := le_antisymm (not_lt.1 hb) measureReal_nonneg
      rw [posteriorProb, measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
      exact hz.resolve_right (measure_ne_top _ _)
    change _ * L {x | x.2.1 = b} = L ((fun x => x.2.1) ⁻¹' {b}) * _
    rw [h0]
    simp [show (fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => x.2.1) ⁻¹' {b} = {x | x.2.1 = b} from rfl, h0]

/-- **For a finite measure space, a finite nonempty set of actions with measurable singletons and a
nonempty standard Borel space of outcomes, at every history $h$ and for every action $a$, the
posterior kernel of $Y_{t,a}$ given $A^*$ sends the posterior law of the optimal action to the
posterior law $Q_a$ of $Y_{t,a}$.** Let $(\Omega, P)$ be a finite measure space, $\mathcal A$ a
finite nonempty set of actions with measurable singletons, $\mathcal Y$ a nonempty standard Borel
space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal action and, for each round
$t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions; round $t$ observes
$Z_t = (A_t, Y_{t, A_t})$ and $H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. The
posterior law $L_h$ at a history $h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$;
$\alpha_b = L_h(A^* = b)$, and $Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome
$Y_{t,a}$ and of $Y_{t,a}$ given $A^* = b$.

Source: derived here. -/
theorem comp_posteriorCondOutcomeKernel (h : Fin t → 𝒜 × 𝒴) (a : 𝒜) :
    posteriorCondOutcomeKernel P Astar A Y t h a ∘ₘ
        (posteriorOptimalLaw P Astar A Y t h : Measure 𝒜) =
      posteriorOutcomeLaw P Astar A Y t h a := by
  have h1 : Measurable fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => x.2.1 := measurable_fst.comp measurable_snd
  have hm : Measurable fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => x.2.2 a :=
    (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)
  rw [← Measure.snd_compProd, compProd_posteriorCondOutcomeKernel, Measure.snd,
    Measure.map_map measurable_snd (h1.prodMk hm)]
  rfl

/-- **For a finite measure space, a finite nonempty set of actions with measurable singletons and a
nonempty standard Borel space of outcomes, at every history $h$ and for every action $a$,
$I_t(A^*; Y_{t,a}) = \sum_{b \in S} \alpha_b D(Q_{a \mid b} \,\|\, Q_a)$, where $I_t$ is the
posterior mutual information, $\alpha_b$ the posterior probability that $b$ is optimal,
$S = \{b : \alpha_b > 0\}$, $Q_a$ and $Q_{a \mid b}$ the posterior laws of $Y_{t,a}$ unconditioned
and given $A^* = b$, and $D$ the Kullback–Leibler divergence.** Let $(\Omega, P)$ be a finite
measure space, $\mathcal A$ a finite nonempty set of actions with measurable singletons,
$\mathcal Y$ a nonempty standard Borel space of outcomes, $A^* : \Omega \to \mathcal A$ the optimal
action and, for each round $t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played and
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions; round $t$ observes
$Z_t = (A_t, Y_{t, A_t})$ and $H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. The
posterior law $L_h$ at a history $h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$;
$\alpha_b = L_h(A^* = b)$, and $Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome
$Y_{t,a}$ and of $Y_{t,a}$ given $A^* = b$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 3, Fact 6, in substance. Derived here:
the statement for the posterior laws. -/
theorem posteriorMutualInfo_eq_sum (h : Fin t → 𝒜 × 𝒴) (a : 𝒜) :
    posteriorMutualInfo P Astar A Y t h a =
      ∑ b ∈ Finset.univ.filter (fun b => 0 < posteriorProb P Astar A Y t h b),
        ENNReal.ofReal (posteriorProb P Astar A Y t h b) *
          klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
            (posteriorOutcomeLaw P Astar A Y t h a) := by
  have h1 : Measurable fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => x.2.1 := measurable_fst.comp measurable_snd
  rw [posteriorMutualInfo, ← (KernelChannel.expectedRowKL_min_at_output
    (posteriorCondOutcomeKernel P Astar A Y t h a) (posteriorOptimalLaw P Astar A Y t h)).1]
  change ∫⁻ b, klDiv (posteriorCondOutcomeKernel P Astar A Y t h a b)
    (posteriorCondOutcomeKernel P Astar A Y t h a ∘ₘ
      (posteriorOptimalLaw P Astar A Y t h : Measure 𝒜)) ∂(posteriorOptimalLaw P Astar A Y t h :
        Measure 𝒜) = _
  rw [comp_posteriorCondOutcomeKernel, lintegral_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hP : (posteriorOptimalLaw P Astar A Y t h : Measure 𝒜) {b} =
      ENNReal.ofReal (posteriorProb P Astar A Y t h b) := by
    rw [posteriorProb, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact Measure.map_apply h1 (measurableSet_singleton b)
  rw [hP, mul_comm]
  change _ * klDiv (if 0 < posteriorProb P Astar A Y t h b then _ else _) _ = _
  split_ifs with hb
  · rfl
  · rw [le_antisymm (not_lt.1 hb) measureReal_nonneg, ENNReal.ofReal_zero, zero_mul]

variable {P Astar A Y t}

/-- **The information identity under posterior sampling: for a finite measure space, a finite
nonempty set of actions with measurable singletons, a nonempty standard Borel space of outcomes,
measurable optimal action, actions and outcomes and a round $t$ that follows posterior sampling,
almost surely $g_t = \sum_{a \in S} \alpha_a I_t(A^*; Y_{t,a})$ and
$g_t = \sum_{a, b \in S} \alpha_a \alpha_b D(Q_{a \mid b} \,\|\, Q_a)$ at the history $H_t$, where
$g_t$ is the posterior information gain about $A^*$, $\alpha_a$ the posterior probability that $a$
is optimal, $S = \{a : \alpha_a > 0\}$, $I_t$ the posterior mutual information, $Q_a$ and
$Q_{a \mid b}$ the posterior laws of $Y_{t,a}$ unconditioned and given $A^* = b$, and $D$ the
Kullback–Leibler divergence.** Let $(\Omega, P)$ be a finite measure space, $\mathcal A$ a finite
nonempty set of actions with measurable singletons, $\mathcal Y$ a nonempty standard Borel space of
outcomes, $A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played and $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions; round $t$ observes $Z_t = (A_t, Y_{t, A_t})$ and
$H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. The posterior law $L_h$ at a history
$h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$; $\alpha_b = L_h(A^* = b)$, and
$Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome $Y_{t,a}$ and of $Y_{t,a}$ given
$A^* = b$; $g_t = h(q_t) - \mathbb{E}[h(q_{t+1}) \mid \mathcal F_t]$ is the information gain,
$I_t(A^*; Y_{t,a})$ the mutual information under $L_h$ of $A^*$ and $Y_{t,a}$, and $D$ the
Kullback–Leibler divergence, in nats.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.1, Proposition 2, in substance. -/
theorem posteriorInfoGain_ae_eq_sum_posteriorMutualInfo (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s))
    (hTS : IsPosteriorSampling P Astar A Y t) :
    ∀ᵐ ω ∂P,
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
                  (posteriorOutcomeLaw P Astar A Y t (history A Y t ω) a)).toReal := by
  have hH := measurable_history hA hY t
  filter_upwards [posteriorInfoGain_ae_eq_sum_klDiv hAstar hA hY,
    ae_of_ae_map hH.aemeasurable hTS] with ω hg hts
  set h := history A Y t ω
  set α := posteriorProb P Astar A Y t h with hα
  have hα0 : ∀ a, 0 ≤ α a := fun a => measureReal_nonneg
  have hL : ∀ a, posteriorJointLaw P Astar A Y t h {x | x.2.1 = a} = ENNReal.ofReal (α a) :=
    fun a => by rw [hα, posteriorProb, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- each term of a double sum with a positive weight is finite
  have hterm : ∀ a b, 0 < α b → ENNReal.ofReal (α a) *
      klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
        (posteriorOutcomeLaw P Astar A Y t h a) ≠ ∞ := by
    intro a b hb
    rcases eq_or_lt_of_le (hα0 a) with ha | ha
    · rw [← ha, ENNReal.ofReal_zero, zero_mul]
      exact ENNReal.zero_ne_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (klDiv_posteriorCondOutcomeLaw_ne_top P Astar A Y t h a hb)
  -- the divergence of the observation given `b` splits over the action played
  have hsplit : ∀ b ∈ Finset.univ.filter (fun b => 0 < α b),
      (klDiv (posteriorCondObsLaw P Astar A Y t h b) (posteriorObsLaw P Astar A Y t h)).toReal =
        ∑ a ∈ Finset.univ.filter (fun a => 0 < α a),
          α a * (klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
          (posteriorOutcomeLaw P Astar A Y t h a)).toReal := by
    intro b hb
    have hb' : 0 < α b := (Finset.mem_filter.1 hb).2
    have hk : klDiv (((posteriorJointLaw P Astar A Y t h)[|{x | x.2.1 = b}]).map drawObs)
        ((posteriorJointLaw P Astar A Y t h).map drawObs) = ∑ a, ENNReal.ofReal (α a) *
          klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
            (posteriorOutcomeLaw P Astar A Y t h a) := by
      have := klDiv_map_drawObs_cond (posteriorJointLaw P Astar A Y t h) hts.1 hts.2 b
      simp only [hL] at this
      exact this
    change (klDiv (((posteriorJointLaw P Astar A Y t h)[|{x | x.2.1 = b}]).map drawObs)
      ((posteriorJointLaw P Astar A Y t h).map drawObs)).toReal = _
    rw [hk, ENNReal.toReal_sum fun a _ => hterm a b hb']
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα0 _)]
    refine (Finset.sum_filter_of_ne fun a _ hne => ?_).symm
    exact lt_of_le_of_ne (hα0 a) (Ne.symm (left_ne_zero_of_mul hne))
  have hI : ∀ a, (posteriorMutualInfo P Astar A Y t h a).toReal =
      ∑ b ∈ Finset.univ.filter (fun b => 0 < α b),
        α b * (klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
          (posteriorOutcomeLaw P Astar A Y t h a)).toReal := by
    intro a
    rw [posteriorMutualInfo_eq_sum, ENNReal.toReal_sum fun b hb => ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top
        (klDiv_posteriorCondOutcomeLaw_ne_top P Astar A Y t h a (Finset.mem_filter.1 hb).2)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα0 b)]
  have hdouble : posteriorInfoGain P Astar A Y t ω =
      ∑ a ∈ Finset.univ.filter (fun a => 0 < α a), ∑ b ∈ Finset.univ.filter (fun b => 0 < α b),
        α a * α b * (klDiv (posteriorCondOutcomeLaw P Astar A Y t h a b)
          (posteriorOutcomeLaw P Astar A Y t h a)).toReal := by
    rw [hg, Finset.sum_congr rfl fun b hb => by rw [hsplit b hb], Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  refine ⟨?_, hdouble⟩
  rw [hdouble]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hI, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end Bandit

section ThompsonSampling

variable {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
  [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴] {P : Measure Ω}
  [IsProbabilityMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴}

/-- **The information identity under Thompson sampling: for a probability space, a finite nonempty
set of actions with measurable singletons, a nonempty standard Borel space of outcomes, a measurable
space of randomizations, measurable optimal action, outcomes and randomizations and Thompson
sampling with fresh randomization, in every round $t$ almost surely
$g_t = \sum_{a \in S} \alpha_a I_t(A^*; Y_{t,a})$ and
$g_t = \sum_{a, b \in S} \alpha_a \alpha_b D(Q_{a \mid b} \,\|\, Q_a)$ at the history $H_t$, where
$g_t$ is the posterior information gain about $A^*$, $\alpha_a$ the posterior probability that $a$
is optimal, $S = \{a : \alpha_a > 0\}$, $I_t$ the posterior mutual information, $Q_a$ and
$Q_{a \mid b}$ the posterior laws of $Y_{t,a}$ unconditioned and given $A^* = b$, and $D$ the
Kullback–Leibler divergence.** Let $(\Omega, P)$ be a probability space, $\mathcal A$ a finite
nonempty set of actions with measurable singletons, $\mathcal Y$ a nonempty standard Borel space of
outcomes, $\mathcal U$ a measurable space of randomizations, $A^* : \Omega \to \mathcal A$ the
optimal action and, for each round $t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action
played, $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions and
$U_t : \Omega \to \mathcal U$ the randomization; round $t$ observes $Z_t = (A_t, Y_{t, A_t})$ and
$H_t = (Z_0, \dots, Z_{t-1})$ is the history before round $t$. Thompson sampling with fresh
randomization plays $A_t = \varphi_t(H_t, U_t)$ with measurable rules $\varphi_t$ and $U_t$
independent of the joint tuple of $A^*$, all outcomes and earlier randomizations, and
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$ almost surely for every action $a$,
where $\mathcal F_t$ is the $\sigma$-algebra generated by $H_t$. The posterior law $L_h$ at a
history $h$ is the conditional law of $(A_t, A^*, Y_t)$ given $H_t = h$; $\alpha_b = L_h(A^* = b)$,
and $Q_a$ and $Q_{a \mid b}$ are the laws under $L_h$ of the outcome $Y_{t,a}$ and of $Y_{t,a}$
given $A^* = b$; $g_t = h(q_t) - \mathbb{E}[h(q_{t+1}) \mid \mathcal F_t]$ is the information gain,
with $q_t(b) = P(A^* = b \mid \mathcal F_t)$ and $h(q) = -\sum_b q_b \log q_b$, $I_t(A^*; Y_{t,a})$
the mutual information under $L_h$ of $A^*$ and $Y_{t,a}$, and $D$ the Kullback–Leibler divergence,
in nats.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.1, Proposition 2, in substance. -/
theorem IsThompsonSampling.posteriorInfoGain_ae_eq_sum_posteriorMutualInfo {𝒰 : Type*}
    [MeasurableSpace 𝒰] {U : ℕ → Ω → 𝒰}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} (hTS : IsThompsonSampling P Astar A Y U φ)
    (hAstar : Measurable Astar) (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) (t : ℕ) :
    ∀ᵐ ω ∂P,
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
                  (posteriorOutcomeLaw P Astar A Y t (history A Y t ω) a)).toReal :=
  Cslib.MachineLearning.PosteriorInformationRatio.posteriorInfoGain_ae_eq_sum_posteriorMutualInfo
    hAstar (hTS.1.measurable_action hY hU) hY (hTS.isPosteriorSampling hAstar hY hU t)

end ThompsonSampling

end Cslib.MachineLearning.PosteriorInformationRatio
