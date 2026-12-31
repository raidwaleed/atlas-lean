/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.DecisionMaking.DecisionEstimationCoefficient
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.HellingerDistanceGaussian
import CSLibExt.MachineLearning.DecisionMaking.ConditionalRegret

/-!
# The constrained decision-estimation coefficient and its value for Gaussian bandits

In decision making with structured observations, the constrained decision-estimation coefficient of
a class $\mathcal M$ of models at a radius $\varepsilon > 0$ is the value of a game: the learner
picks a law $p$ on the decisions, an adversary picks a model $M$ whose laws are, on average over
$p$, within squared Hellinger distance $\varepsilon^2$ of those of a reference model $\bar M$, and
the learner pays its expected regret under $M$. The coefficient of the class is the supremum over
the reference models that are mixtures of models in $\mathcal M$:

$$\mathrm{dec}^c_\varepsilon(\mathcal M) = \sup_{\bar M \in \mathrm{co}(\mathcal M)}
  \mathrm{dec}^c_\varepsilon(\mathcal M \cup \{\bar M\}, \bar M).$$

For $K \ge 2$ arms, the class of Gaussian bandits with unit variance and means in $[0, 1]$ has
$\mathrm{dec}^c_\varepsilon \ge \varepsilon \sqrt{K/2}$ whenever $\varepsilon \sqrt{2K} \le 1/2$.

**Proof.** Take as reference the bandit $\bar M$ with all means $1/2$. A law $p$ on the arms gives
some arm $i$ probability at most $1/K$. The bandit $M_i$ that raises the mean of arm $i$ by
$\Delta = \varepsilon \sqrt{2K} \le 1/2$ differs from $\bar M$ only on arm $i$, where
$D_H^2 \le \Delta^2/4$ (`HellingerDistanceGaussian`), so it meets the constraint:
$p(i) \Delta^2/4 \le \varepsilon^2/2$. The regret of $p$ under $M_i$ is
$(1 - p(i)) \Delta \ge \Delta/2 = \varepsilon \sqrt{K/2}$.

* `constrainedDecRef`, `constrainedDec`: the coefficient relative to a reference model, and of a
  class.
* `gaussianBandit`, `gaussianBanditClass`, `meanReward_gaussianBandit`: Gaussian bandits with unit
  variance as models on `Fin K`, and the class with means in $[0, 1]$.
* `mul_sqrt_le_constrainedDec_gaussianBanditClass`: the lower bound.

## References

* D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
  making*, lecture notes, arXiv:2312.16730v2, Section 7.5.1, Eqs. (7.30) and (7.31) (the constrained
  coefficient), Proposition 8.1 and Section 8.5 (Example 7.4, continued) (the bandit bound), in
  substance.
* D. J. Foster, N. Golowich and Y. Han, "Tight guarantees for interactive decision making with the
  decision-estimation coefficient", *Proceedings of Thirty Sixth Conference on Learning Theory*,
  PMLR 195 (2023), 3969–4043, Section 1.3, Eqs. (7) to (9), in substance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.HellingerDistance
open scoped NNReal ENNReal

namespace Cslib.MachineLearning.DecisionMaking

section General

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

/-- **The constrained decision-estimation coefficient of a class of models relative to a reference
model: the infimum, over the probability laws on the decisions, of the supremum of the expected
regret over the models of the class whose mean squared Hellinger distance to the reference model is
at most the square of the radius.** In decision making with structured observations, a model $M$
assigns each decision $\pi$ a probability law $M(\pi)$ on pairs of a real reward and an observation,
with mean reward $f^M(\pi)$; $D_H^2 = 2\, d_{\mathrm{Hell}}^2$ is the squared Hellinger distance.
For a radius $\varepsilon$, a class $\mathcal M$ of models and a reference model $\bar M$, the
coefficient is

$$\mathrm{dec}^c_\varepsilon(\mathcal M, \bar M) = \inf_p \sup_{M \in \mathcal M_p}
  \mathbb{E}_{\pi \sim p}\Bigl[\sup_{\pi'} f^M(\pi') - f^M(\pi)\Bigr],$$

where $p$ ranges over the probability laws on the decisions and $\mathcal M_p$ is the set of the
models $M \in \mathcal M$ with
$\mathbb{E}_{\pi \sim p} D_H^2(M(\pi), \bar M(\pi)) \le \varepsilon^2$.

Real suprema and infima are those of Mathlib: a supremum over no model, or of values unbounded
above, is $0$, an infimum of values unbounded below is $0$, and the integral of a function that is
not integrable is $0$. For a class whose models have mean rewards in $[0, 1]$, every expected regret
lies in $[0, 1]$, so the supremum over models and the infimum over laws are those of bounded sets.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
making*, lecture notes, arXiv:2312.16730v2, Section 7.5.1, Eq. (7.30), stated there for
$\varepsilon > 0$ and models whose mean rewards lie in $[0, 1]$, with the mean reward of an optimal
decision in place of the supremum of the mean rewards, in substance. Introduced here, as notation:
this definition. -/
noncomputable def constrainedDecRef (ε : ℝ) (𝓜 : Set (Model D O)) (M' : Model D O) : ℝ :=
  ⨅ p : ProbabilityMeasure D, ⨆ M : {M : Model D O // M ∈ 𝓜 ∧
      ∫ π, 2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2 ∂(p : Measure D) ≤ ε ^ 2},
    ∫ π, ((⨆ π', (M : Model D O).meanReward π') - (M : Model D O).meanReward π) ∂(p : Measure D)

/-- **The constrained decision-estimation coefficient of a class of models: the supremum, over the
mixtures of models of the class, of the coefficient of the class with the mixture added, relative to
the mixture.** In decision making with structured observations, a model $M$ assigns each decision
$\pi$ a probability law $M(\pi)$ on pairs of a real reward and an observation, with mean reward
$f^M(\pi)$; $D_H^2 = 2\, d_{\mathrm{Hell}}^2$ is the squared Hellinger distance. For a radius
$\varepsilon$ and a class $\mathcal M$ of models,

$$\mathrm{dec}^c_\varepsilon(\mathcal M) =
  \sup_{\bar M \in \mathrm{co}(\mathcal M)}
  \mathrm{dec}^c_\varepsilon(\mathcal M \cup \{\bar M\}, \bar M),$$

the supremum over the set $\mathrm{co}(\mathcal M)$ of the mixtures $\bar M = \sum_i w_i M_i$ of
models in $\mathcal M$, with weights $w_i \ge 0$ summing to $1$, of the coefficient relative to
$\bar M$,

$$\mathrm{dec}^c_\varepsilon(\mathcal M, \bar M) = \inf_p \sup_{M \in \mathcal M_p}
  \mathbb{E}_{\pi \sim p}\Bigl[\sup_{\pi'} f^M(\pi') - f^M(\pi)\Bigr],$$

where $p$ ranges over the probability laws on the decisions and $\mathcal M_p$ is the set of the
models $M \in \mathcal M$ with
$\mathbb{E}_{\pi \sim p} D_H^2(M(\pi), \bar M(\pi)) \le \varepsilon^2$.

Real suprema and infima are those of Mathlib: a supremum over no model, or of values unbounded
above, is $0$, an infimum of values unbounded below is $0$, and the integral of a function that is
not integrable is $0$. For a class whose models have mean rewards in $[0, 1]$, every expected regret
lies in $[0, 1]$, so the supremum over models and the infimum over laws are those of bounded sets.
With no mixtures, as for the empty class, the supremum is $0$.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
making*, lecture notes, arXiv:2312.16730v2, Section 7.5.1, Eq. (7.31), in substance. Introduced
here, as notation: this definition. -/
noncomputable def constrainedDec (ε : ℝ) (𝓜 : Set (Model D O)) : ℝ :=
  ⨆ M' : mixtures 𝓜, constrainedDecRef ε (𝓜 ∪ {(M' : Model D O)}) M'

/-- **For a model with every mean reward in $[0,1]$ and any probability law $p$ on its decisions,
the expected gap between the supremum of the model's mean rewards and the mean reward of the
sampled decision lies in $[0,1]$.** The expectation is the real Bochner integral; it is zero if the
gap is not integrable.

Source: derived here. -/
theorem integral_regret_mem_Icc {M : Model D O}
    (hM : ∀ π, M.meanReward π ∈ Set.Icc (0 : ℝ) 1) (p : ProbabilityMeasure D) :
    ∫ π, ((⨆ π', M.meanReward π') - M.meanReward π) ∂(p : Measure D) ∈ Set.Icc (0 : ℝ) 1 := by
  have hgap : ∀ π, (⨆ π', M.meanReward π') - M.meanReward π ∈ Set.Icc (0 : ℝ) 1 := by
    intro π
    have hbdd : BddAbove (Set.range M.meanReward) := ⟨1, Set.forall_mem_range.2 fun π' => (hM π').2⟩
    have h1 : M.meanReward π ≤ ⨆ π', M.meanReward π' := le_ciSup hbdd π
    have h2 : (⨆ π', M.meanReward π') ≤ 1 := Real.iSup_le (fun π' => (hM π').2) zero_le_one
    constructor <;> linarith [(hM π).1]
  constructor
  · exact integral_nonneg fun π => (hgap π).1
  · have h := norm_integral_le_of_norm_le_const (μ := (p : Measure D)) (C := 1)
      (Filter.Eventually.of_forall fun π => by
        rw [Real.norm_of_nonneg (hgap π).1]; exact (hgap π).2)
    rw [probReal_univ, mul_one] at h
    exact (le_abs_self _).trans h

-- The constrained coefficient of a class of models with mean rewards in `[0, 1]` is at most `1`.
private lemma constrainedDecRef_le_one {ε : ℝ} {𝓜 : Set (Model D O)}
    (h𝓜 : ∀ M ∈ 𝓜, ∀ π, M.meanReward π ∈ Set.Icc (0 : ℝ) 1) (M' : Model D O) :
    constrainedDecRef ε 𝓜 M' ≤ 1 := by
  unfold constrainedDecRef
  set F : ProbabilityMeasure D → ℝ := fun p => ⨆ M : {M : Model D O // M ∈ 𝓜 ∧
      ∫ π, 2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2 ∂(p : Measure D) ≤ ε ^ 2},
    ∫ π, ((⨆ π', (M : Model D O).meanReward π') - (M : Model D O).meanReward π) ∂(p : Measure D)
  have hF : ∀ p, F p ≤ 1 := fun p =>
    Real.iSup_le (fun M => (integral_regret_mem_Icc (h𝓜 _ M.2.1) p).2) zero_le_one
  rcases isEmpty_or_nonempty (ProbabilityMeasure D) with hD | hne
  · rw [Real.iInf_of_isEmpty]; exact zero_le_one
  · obtain ⟨p₀⟩ := hne
    by_cases hb : BddBelow (Set.range F)
    · exact (ciInf_le hb p₀).trans (hF p₀)
    · rw [Real.iInf_of_not_bddBelow hb]; exact zero_le_one

-- A mixture of models with bounded means (integrable rewards, mean rewards in `[0, 1]`) has mean
-- rewards in `[0, 1]`.
private lemma meanReward_mem_Icc_of_mem_mixtures {𝓜 : Set (Model D O)}
    (h𝓜 : ∀ M ∈ 𝓜, M.HasBoundedMeans) {M' : Model D O} (hM' : M' ∈ mixtures 𝓜) (π : D) :
    M'.meanReward π ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨n, w, Ms, hMs, hw, hker⟩ := hM'
  have hmean : M'.meanReward π = ∑ i, (w i : ℝ) * (Ms i).meanReward π := by
    rw [Model.meanReward, hker π, integral_finsetSum_measure fun i _ =>
      ((h𝓜 _ (hMs i) π).1).smul_measure ENNReal.coe_ne_top]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, Model.meanReward]
  rw [hmean]
  have hw' : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast hw
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (w i).2 (h𝓜 _ (hMs i) π).2.1
  · calc ∑ i, (w i : ℝ) * (Ms i).meanReward π ≤ ∑ i, (w i : ℝ) * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h𝓜 _ (hMs i) π).2.2 (w i).2
      _ = 1 := by simp only [mul_one]; exact hw'

end General

section Gaussian

/-- **The Gaussian bandit with unit variance as a model: for $K$ arms and means
$\mu \in \mathbb R^K$, the Gaussian bandit $M_\mu$ is the model on the decisions $\{1, \dots, K\}$
with no observation whose arm $i$ has reward law $N(\mu_i, 1)$.**

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
making*, lecture notes, arXiv:2312.16730v2, Section 7.1 and Example 7.4, in substance. Introduced
here, as notation: this definition. -/
noncomputable def gaussianBandit {K : ℕ} (μ : Fin K → ℝ) : Model (Fin K) Unit :=
  ofBandit ⟨fun i => gaussianReal (μ i) 1, fun _ => inferInstance⟩

/-- **The class of Gaussian bandits with unit variance and means in $[0, 1]$: for $K$ arms, the set
of the models $M_\mu$ with $\mu_i \in [0, 1]$ for every arm $i$, where $M_\mu$ is the model on the
decisions $\{1, \dots, K\}$ with no observation whose arm $i$ has reward law $N(\mu_i, 1)$.**

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
making*, lecture notes, arXiv:2312.16730v2, Proposition 8.1, in substance. Introduced here, as
notation: this definition. -/
def gaussianBanditClass (K : ℕ) : Set (Model (Fin K) Unit) :=
  {M | ∃ μ : Fin K → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) ∧ M = gaussianBandit μ}

variable {K : ℕ}

-- The law of an arm of a Gaussian bandit is the Gaussian law, paired with the unique observation.
private lemma gaussianBandit_kernel (μ : Fin K → ℝ) (a : Fin K) :
    (gaussianBandit μ).kernel a = (gaussianReal (μ a) 1).map fun x => (x, ()) := by
  simp only [gaussianBandit, ofBandit]
  rw [Kernel.map_apply _ (by fun_prop)]
  rfl

/-- **For $K$ arms and means $\mu \in \mathbb R^K$, the mean reward of arm $a$ in the Gaussian
bandit $M_\mu$ with unit variance is $\mu_a$.** For $K$ arms and means $\mu \in \mathbb R^K$, the
Gaussian bandit $M_\mu$ is the model on the decisions $\{1, \dots, K\}$ with no observation whose
arm $i$ has reward law $N(\mu_i, 1)$.

Source: derived here. -/
theorem meanReward_gaussianBandit (μ : Fin K → ℝ) (a : Fin K) :
    (gaussianBandit μ).meanReward a = μ a := by
  rw [gaussianBandit, meanReward_ofBandit]
  exact integral_id_gaussianReal

-- The Gaussian bandits with means in `[0, 1]` have bounded means.
private lemma hasBoundedMeans_of_mem_gaussianBanditClass {M : Model (Fin K) Unit}
    (hM : M ∈ gaussianBanditClass K) : M.HasBoundedMeans := by
  obtain ⟨μ, hμ, rfl⟩ := hM
  let ν : Cslib.MachineLearning.Bandit.StochasticBandit K :=
    ⟨fun i ↦ gaussianReal (μ i) 1, fun _ ↦ inferInstance⟩
  have h := (ofRewardKernel_gaussian ν.armKernel μ hμ
    (fun i ↦ Cslib.MachineLearning.Bandit.StochasticBandit.armKernel_apply ν i)).1
  exact h

-- `D²_H` between two arms of Gaussian bandits.
private lemma two_mul_hellingerDist_sq_gaussianBandit_le (μ μ' : Fin K → ℝ) (a : Fin K) :
    2 * hellingerDist ((gaussianBandit μ).kernel a) ((gaussianBandit μ').kernel a) ^ 2 ≤
      (μ a - μ' a) ^ 2 / 4 := by
  rw [gaussianBandit_kernel, gaussianBandit_kernel,
    hellingerDist_map (measurableEmbedding_prod_mk_right ()), ]
  simpa using two_mul_hellingerDist_sq_gaussianReal_le (μ a) (μ' a) one_ne_zero

/-- **For $K \ge 2$ arms and a radius $\varepsilon > 0$ with $\varepsilon \sqrt{2K} \le 1/2$, the
constrained decision-estimation coefficient of the class of Gaussian bandits with unit variance and
means in $[0, 1]$ is at least $\varepsilon \sqrt{K/2}$.** For $K$ arms and means
$\mu \in \mathbb R^K$, the Gaussian bandit $M_\mu$ is the model on the decisions $\{1, \dots, K\}$
with no observation whose arm $i$ has reward law $N(\mu_i, 1)$. In decision making with structured
observations, a model $M$ assigns each decision $\pi$ a probability law $M(\pi)$ on pairs of a real
reward and an observation, with mean reward $f^M(\pi)$; $D_H^2 = 2\, d_{\mathrm{Hell}}^2$ is the
squared Hellinger distance. The constrained coefficient of a class $\mathcal M$ is

$$\mathrm{dec}^c_\varepsilon(\mathcal M) =
  \sup_{\bar M \in \mathrm{co}(\mathcal M)}
  \mathrm{dec}^c_\varepsilon(\mathcal M \cup \{\bar M\}, \bar M),$$

the supremum over the set $\mathrm{co}(\mathcal M)$ of the mixtures $\bar M$ of models in
$\mathcal M$, with

$$\mathrm{dec}^c_\varepsilon(\mathcal M, \bar M) = \inf_p \sup_{M \in \mathcal M_p}
  \mathbb{E}_{\pi \sim p}\Bigl[\sup_{\pi'} f^M(\pi') - f^M(\pi)\Bigr],$$

where $p$ ranges over the probability laws on the decisions and $\mathcal M_p$ is the set of the
models $M \in \mathcal M$ with
$\mathbb{E}_{\pi \sim p} D_H^2(M(\pi), \bar M(\pi)) \le \varepsilon^2$.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
making*, lecture notes, arXiv:2312.16730v2, Proposition 8.1 and Section 8.5 (Example 7.4,
continued), in substance. -/
theorem mul_sqrt_le_constrainedDec_gaussianBanditClass (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hεK : ε * √(2 * K) ≤ 1 / 2) :
    ε * √(K / 2) ≤ constrainedDec ε (gaussianBanditClass K) := by
  classical
  have : NeZero K := ⟨by omega⟩
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set 𝓜 := gaussianBanditClass K
  set Δ : ℝ := ε * √(2 * K) with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔsq : Δ ^ 2 = 2 * K * ε ^ 2 := by
    rw [hΔ, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hhalf : Δ / 2 = ε * √(K / 2) := by
    have h4 : √(2 * (K : ℝ)) = 2 * √(K / 2) := by
      rw [show 2 * (K : ℝ) = 2 ^ 2 * (K / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [hΔ, h4]; ring
  -- The reference model with all means `1/2`.
  set Mbar := gaussianBandit (K := K) fun _ => 1 / 2
  have hMbar : Mbar ∈ 𝓜 := ⟨fun _ => 1 / 2, fun _ => ⟨by norm_num, by norm_num⟩, rfl⟩
  have hmix : Mbar ∈ mixtures 𝓜 :=
    ⟨1, fun _ => 1, fun _ => Mbar, fun _ => hMbar, by simp, fun π => by simp⟩
  -- The bound by `1` of every constrained coefficient with a mixture as reference.
  have hbdd : BddAbove (Set.range fun M' : mixtures 𝓜 =>
      constrainedDecRef ε (𝓜 ∪ {(M' : Model (Fin K) Unit)}) M') := by
    refine ⟨1, Set.forall_mem_range.2 fun M' => constrainedDecRef_le_one (fun M hM => ?_) _⟩
    rcases hM with hM | hM
    · exact fun π => (hasBoundedMeans_of_mem_gaussianBanditClass hM π).2
    · rw [Set.mem_singleton_iff.1 hM]
      exact meanReward_mem_Icc_of_mem_mixtures (fun M hM =>
        hasBoundedMeans_of_mem_gaussianBanditClass hM) M'.2
  refine le_ciSup_of_le hbdd ⟨Mbar, hmix⟩ ?_
  change ε * √(K / 2) ≤ constrainedDecRef ε (𝓜 ∪ {Mbar}) Mbar
  unfold constrainedDecRef
  have : Nonempty (ProbabilityMeasure (Fin K)) := ⟨⟨Measure.dirac 0, inferInstance⟩⟩
  refine le_ciInf fun p => ?_
  -- An arm of probability at most `1 / K`.
  obtain ⟨i, hi⟩ : ∃ i, (p : Measure (Fin K)).real {i} ≤ 1 / K := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ a, (p : Measure (Fin K)).real {a} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    have : ∑ _a : Fin K, (1 / K : ℝ) < ∑ a, (p : Measure (Fin K)).real {a} :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hcon a
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    field_simp at this
    linarith
  -- The alternative raising arm `i` by `Δ`.
  set μi : Fin K → ℝ := fun j => if j = i then 1 / 2 + Δ else 1 / 2 with hμi
  have hΔhalf : Δ ≤ 1 / 2 := hεK
  have hMi : gaussianBandit μi ∈ 𝓜 := ⟨μi, fun j => by
    by_cases hj : j = i <;> simp only [hμi, hj, ite_true, ite_false] <;> constructor <;>
      linarith, rfl⟩
  have hint : ∀ f : Fin K → ℝ, ∫ π, f π ∂(p : Measure (Fin K)) =
      ∑ a, (p : Measure (Fin K)).real {a} * f a := fun f => by
    rw [integral_fintype (.of_finite)]; simp [smul_eq_mul]
  have hcons : ∫ π, 2 * hellingerDist ((gaussianBandit μi).kernel π) (Mbar.kernel π) ^ 2
      ∂(p : Measure (Fin K)) ≤ ε ^ 2 := by
    rw [hint]
    calc ∑ a, (p : Measure (Fin K)).real {a} *
          (2 * hellingerDist ((gaussianBandit μi).kernel a) (Mbar.kernel a) ^ 2)
        ≤ ∑ a, (p : Measure (Fin K)).real {a} * (if a = i then Δ ^ 2 / 4 else 0) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          have h : 2 * hellingerDist ((gaussianBandit μi).kernel a) (Mbar.kernel a) ^ 2 ≤
              (μi a - 1 / 2) ^ 2 / 4 := two_mul_hellingerDist_sq_gaussianBandit_le μi _ a
          by_cases ha : a = i
          · simp only [hμi, ha, ite_true] at h ⊢
            convert h using 1; ring
          · simp only [hμi, ha, ite_false, sub_self] at h ⊢
            simpa using h
      _ = (p : Measure (Fin K)).real {i} * (Δ ^ 2 / 4) := by
          rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]; simp
      _ ≤ 1 / K * (Δ ^ 2 / 4) := mul_le_mul_of_nonneg_right hi (by positivity)
      _ ≤ ε ^ 2 := by
          rw [hΔsq]; field_simp; nlinarith [sq_nonneg ε]
  have hmax : (⨆ π', (gaussianBandit μi).meanReward π') = 1 / 2 + Δ := by
    simp_rw [meanReward_gaussianBandit]
    refine le_antisymm (ciSup_le fun j => ?_) ?_
    · by_cases hj : j = i <;> simp only [hμi, hj, ite_true, ite_false] <;> linarith
    · exact le_ciSup_of_le (Set.finite_range μi).bddAbove i (by simp [hμi])
  have hval : Δ / 2 ≤ ∫ π, ((⨆ π', (gaussianBandit μi).meanReward π') -
      (gaussianBandit μi).meanReward π) ∂(p : Measure (Fin K)) := by
    rw [hmax, hint]
    simp_rw [meanReward_gaussianBandit]
    have hterm : ∀ a, (p : Measure (Fin K)).real {a} * (1 / 2 + Δ - μi a) =
        Δ * (p : Measure (Fin K)).real {a} - (if a = i then Δ * (p : Measure (Fin K)).real {a}
          else 0) := by
      intro a
      by_cases ha : a = i
      · simp only [hμi, ha, ite_true]; ring
      · simp only [hμi, ha, ite_false]; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ,
      Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ite_true]
    have hKi : 1 / (K : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hK0 (by norm_num)]; linarith
    nlinarith
  have hbdd' : BddAbove (Set.range fun M : {M : Model (Fin K) Unit // M ∈ 𝓜 ∪ {Mbar} ∧
      ∫ π, 2 * hellingerDist (M.kernel π) (Mbar.kernel π) ^ 2 ∂(p : Measure (Fin K)) ≤ ε ^ 2} =>
      ∫ π, ((⨆ π', (M : Model (Fin K) Unit).meanReward π') - (M : Model (Fin K) Unit).meanReward π)
        ∂(p : Measure (Fin K))) := by
    refine ⟨1, Set.forall_mem_range.2 fun M => (integral_regret_mem_Icc (fun π => ?_) p).2⟩
    rcases M.2.1 with hM | hM
    · exact (hasBoundedMeans_of_mem_gaussianBanditClass hM π).2
    · rw [Set.mem_singleton_iff.1 hM]; exact (hasBoundedMeans_of_mem_gaussianBanditClass hMbar π).2
  exact le_ciSup_of_le hbdd' ⟨gaussianBandit μi, Or.inl hMi, hcons⟩ (hhalf ▸ hval)

end Gaussian

end Cslib.MachineLearning.DecisionMaking
