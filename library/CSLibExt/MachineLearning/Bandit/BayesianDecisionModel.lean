/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.LinearBanditInformationRatio
import Mathlib.Tactic

/-!
# The finite Bayesian decision model of Thompson sampling

On a probability space, a random model $p^*$ in a measurable space $\mathfrak M$ indexes a joint law
$\kappa(p^*)$ of the outcome vectors $(Y_{t,a})_{a \in \mathcal A}$, where $\kappa$ is a Markov
kernel, the family of outcome laws from which the prior draws. Given the model, the earlier outcome
vectors and the earlier randomizations, the outcome vector $Y_t$ has law $\kappa(p^*)$; the
randomization of each round is independent of the model, of all outcomes and of the earlier
randomizations; and the optimal action $A^*$ maximizes the mean reward
$\int R(y_a) \, d\kappa(p^*)(y)$, ties broken by the order of the actions.

* `meanReward`, `firstMaximizer`, `IsBayesianDecisionModel`: the mean rewards under a model, the
  least maximizer, and the model.
* `IsBayesianDecisionModel.of_conditionallyIID`: the model follows from outcome vectors that are
  independent with common law $\kappa(p^*)$ given the model, in the form
  $P(p^* \in B, Y_s \in C_s, s < n) = \int_B \prod_{s < n} \kappa(p)(C_s) \, dP_{p^*}(p)$, and
  from randomizations each independent of the model, of all outcomes and of the other
  randomizations.
* `IsBayesianDecisionModel.measurable_optimal`: the optimal action is measurable, and a function of
  the model.
* `IsBayesianDecisionModel.condExp_reward`: under Thompson sampling, the conditional mean of the
  reward of an action given the history and the model is its mean reward under the model.
* `IsBayesianDecisionModel.isLinearMeanModel`: mean rewards linear in the features under every
  model give the conditional means of `IsLinearMeanModel`, with no measurable choice of the
  parameters.

**Reading.** The model enters the general theorems only through the measurability of $A^*$ and, for
linear mean rewards, through the conditional mean of the reward given the history and the model,
which is the mean reward under $\kappa(p^*)$ because $Y_t$ is drawn from $\kappa(p^*)$ given
everything before it. The bounds in the model are in `BayesianDecisionModelBounds`.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), §2, pp. 6–7; §6.5, Proposition 5, pp. 18–19.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Finset
  CSLibExt.MachineLearning.OnlineToBatch
open scoped ENNReal

namespace Cslib.MachineLearning.PosteriorInformationRatio

variable {Ω 𝔐 𝒜 𝒴 𝒰 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝔐] [MeasurableSpace 𝒜]
  [MeasurableSpace 𝒴] [MeasurableSpace 𝒰]

/-- **The mean reward of an action under a model: for a kernel $\kappa$ from models to outcome
vectors $y = (y_a)_{a \in \mathcal A}$, a reward $R$, a model $p$ and an action $a$, the mean
$\int R(y_a) \, d\kappa(p)(y)$.**

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §2, pp. 6–7, in substance. Introduced here, as notation:
this definition. -/
noncomputable def meanReward (κ : Kernel 𝔐 (𝒜 → 𝒴)) (R : 𝒴 → ℝ) (p : 𝔐) (a : 𝒜) : ℝ :=
  ∫ y, R (y a) ∂κ p

/-- **The first maximizer: for a finite nonempty linearly ordered set of actions and a real function
$f$ on it, the least action at which $f$ attains its maximum.**

Introduced here, as notation: this definition. -/
noncomputable def firstMaximizer [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜] (f : 𝒜 → ℝ) : 𝒜 :=
  (univ.filter fun a => f a = univ.sup' univ_nonempty f).min'
    (by
      obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' univ_nonempty f
      exact ⟨a, mem_filter.2 ⟨mem_univ a, ha.symm⟩⟩)

section FirstMaximizer

variable [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜]

omit [MeasurableSpace 𝒜] in
/-- **For a finite nonempty linearly ordered set of actions and a real function $f$, an action is
the first maximizer of $f$ if and only if $f$ attains its maximum there and is below its maximum at
every smaller action.**

Source: derived here. -/
theorem firstMaximizer_eq_iff (f : 𝒜 → ℝ) (a : 𝒜) :
    firstMaximizer f = a ↔
      f a = univ.sup' univ_nonempty f ∧ ∀ b < a, f b < univ.sup' univ_nonempty f := by
  have hmem := min'_mem (univ.filter fun a => f a = univ.sup' univ_nonempty f)
    (by
      obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' univ_nonempty f
      exact ⟨a, mem_filter.2 ⟨mem_univ a, ha.symm⟩⟩)
  have hlt : ∀ b, f b ≠ univ.sup' univ_nonempty f → f b < univ.sup' univ_nonempty f :=
    fun b hb => lt_of_le_of_ne (le_sup' f (mem_univ b)) hb
  constructor
  · rintro rfl
    refine ⟨(mem_filter.1 hmem).2, fun b hb => hlt b fun hfb => ?_⟩
    exact absurd (min'_le _ b (mem_filter.2 ⟨mem_univ b, hfb⟩)) (not_le.2 hb)
  · rintro ⟨ha, hb⟩
    have hle : firstMaximizer f ≤ a := min'_le _ a (mem_filter.2 ⟨mem_univ a, ha⟩)
    rcases lt_or_eq_of_le hle with h | h
    · exact absurd (mem_filter.1 hmem).2 (hb _ h).ne
    · exact h

omit [MeasurableSpace 𝒜] in
/-- **For a finite nonempty linearly ordered set of actions, a real function that is strictly
largest at an action $a$ has first maximizer $a$.**

Source: derived here. -/
theorem firstMaximizer_eq_of_lt (f : 𝒜 → ℝ) (a : 𝒜) (h : ∀ b ≠ a, f b < f a) :
    firstMaximizer f = a := by
  have hsup : univ.sup' univ_nonempty f = f a :=
    le_antisymm (sup'_le _ _ fun b _ => by
      rcases eq_or_ne b a with rfl | hb
      · exact le_rfl
      · exact (h b hb).le) (le_sup' f (mem_univ a))
  rw [firstMaximizer_eq_iff, hsup]
  exact ⟨rfl, fun b hb => h b hb.ne⟩

/-- **For a finite nonempty linearly ordered measurable set of actions, the first maximizer is a
measurable function of the real function.**

Source: derived here. -/
theorem measurable_firstMaximizer :
    Measurable (firstMaximizer : (𝒜 → ℝ) → 𝒜) := by
  refine measurable_to_countable' fun a => ?_
  have hsup : Measurable fun f : 𝒜 → ℝ => univ.sup' univ_nonempty f := by
    have h := Finset.measurable_sup' (univ_nonempty (α := 𝒜))
      (f := fun b (f : 𝒜 → ℝ) => f b) (fun b _ => measurable_pi_apply b)
    convert h using 1
    ext f
    simp [Finset.sup'_apply]
  have hset : firstMaximizer ⁻¹' {a} =
      {f : 𝒜 → ℝ | f a = univ.sup' univ_nonempty f} ∩
        ⋂ b, {f : 𝒜 → ℝ | b < a → f b < univ.sup' univ_nonempty f} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, firstMaximizer_eq_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  refine (measurableSet_eq_fun (measurable_pi_apply a) hsup).inter
    (MeasurableSet.iInter fun b => ?_)
  by_cases hb : b < a
  · simpa [hb] using measurableSet_lt (measurable_pi_apply b) hsup
  · simp [hb]

end FirstMaximizer

omit [MeasurableSpace 𝒜] in
/-- **For a kernel from models to outcome vectors and a measurable reward, the vector of mean
rewards of the actions is a measurable function of the model.**

Source: derived here. -/
theorem measurable_meanReward {κ : Kernel 𝔐 (𝒜 → 𝒴)} {R : 𝒴 → ℝ} (hR : Measurable R) :
    Measurable (meanReward κ R) :=
  Measurable.of_eval fun a =>
    ((hR.comp (measurable_pi_apply a)).stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- **The finite Bayesian decision model: on a probability space, a random model $p^*$ indexes,
through a Markov kernel $\kappa$, the law of the outcome vectors; given the model, the earlier
outcome vectors and the earlier randomizations, the outcome vector $Y_t$ of round $t$ has law
$\kappa(p^*)$; the optimal action $A^*$ is the least action at which the mean rewards under $p^*$
are largest; each randomization $U_t$ is independent of the model, of all outcomes and of the
earlier randomizations; and the model, the outcomes, the randomizations and the reward are
measurable, the reward taking values in an interval of length one.** Let $(\Omega, P)$ be a
probability space, $\mathfrak M$ a measurable space of models, $\mathcal A$ a finite nonempty
linearly ordered set of actions, $\mathcal Y$ a measurable space of outcomes and $\mathcal U$ a
measurable space of randomizations, $\kappa$ a Markov kernel from models to outcome vectors
$y = (y_a)_{a \in \mathcal A}$, the family of joint outcome laws, $R : \mathcal Y \to \mathbb R$ a
reward, $p^* : \Omega \to \mathfrak M$ the model drawn from the prior, $A^* : \Omega \to \mathcal A$
the optimal action and, for each round $t = 0, 1, \dots$, $Y_t : \Omega \to \mathcal Y^{\mathcal A}$
the outcome vector and $U_t : \Omega \to \mathcal U$ the randomization. This is the model when:

* the model, the outcome vectors, the randomizations and the reward are measurable, and the reward
  takes values in an interval $[c, c + 1]$;
* given the model, the earlier outcome vectors and the earlier randomizations, $Y_t$ has law
  $\kappa(p^*)$: the joint law of $(p^*, Y_0, \dots, Y_{t-1}, U_0, \dots, U_{t-1})$ and $Y_t$ is the
  law of the first followed by $\kappa(p^*)$;
* $A^*$ is the first maximizer of the mean rewards $\int R(y_a) \, d\kappa(p^*)(y)$, the least
  action at which they are largest;
* $U_t$ is independent of $(p^*, (Y_s)_{s \ge 0}, (U_s)_{s < t})$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §2, pp. 6–7, in substance. Introduced here, as notation:
this definition. -/
-- `[IsProbabilityMeasure P]` and `[IsMarkovKernel κ]` restrict the definition to the model's
-- probability space and family of probability laws.
@[nolint unusedArguments]
structure IsBayesianDecisionModel [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜] (P : Measure Ω)
    [IsProbabilityMeasure P] (κ : Kernel 𝔐 (𝒜 → 𝒴)) [IsMarkovKernel κ] (R : 𝒴 → ℝ)
    (pstar : Ω → 𝔐) (Astar : Ω → 𝒜) (Y : ℕ → Ω → 𝒜 → 𝒴) (U : ℕ → Ω → 𝒰) : Prop where
  /-- The model is measurable. -/
  measurable_model : Measurable pstar
  /-- The outcome vectors are measurable. -/
  measurable_outcome : ∀ t, Measurable (Y t)
  /-- The randomizations are measurable. -/
  measurable_randomization : ∀ t, Measurable (U t)
  /-- The reward is measurable. -/
  measurable_reward : Measurable R
  /-- The reward takes values in an interval of length one. -/
  reward_mem : ∃ c, ∀ y, R y ∈ Set.Icc c (c + 1)
  /-- Given the model, the earlier outcome vectors and the earlier randomizations, the outcome
  vector of a round has the law of the model. -/
  sampling : ∀ t, P.map (fun ω => ((pstar ω, fun s : Fin t => Y s ω, fun s : Fin t => U s ω),
      Y t ω)) =
    P.map (fun ω => (pstar ω, fun s : Fin t => Y s ω, fun s : Fin t => U s ω)) ⊗ₘ
      κ.comap Prod.fst measurable_fst
  /-- The optimal action is the first maximizer of the mean rewards under the model. -/
  optimal_eq : ∀ ω, Astar ω = firstMaximizer (meanReward κ R (pstar ω))
  /-- The randomization of a round is independent of the model, of all outcomes and of the
  randomizations of the earlier rounds. -/
  fresh : ∀ t, IndepFun (U t) (fun ω => (pstar ω, (fun s => Y s ω), fun s : Fin t => U s ω)) P

namespace IsBayesianDecisionModel

section Construction

variable {P : Measure Ω} [IsProbabilityMeasure P] {pstar : Ω → 𝔐} {Y : ℕ → Ω → 𝒜 → 𝒴}
  {U : ℕ → Ω → 𝒰}

omit [MeasurableSpace 𝒜] [IsProbabilityMeasure P] in
-- Events on the randomizations of the first `t` rounds and events on the model and the outcomes
-- are independent when each randomization is independent of the model, of all outcomes and of the
-- other randomizations.
private lemma measure_randomizations_inter (hU : ∀ t, Measurable (U t))
    (hfresh : ∀ t, IndepFun (U t)
      (fun ω => (pstar ω, (fun s => Y s ω), fun s : {s : ℕ // s ≠ t} => U s ω)) P) :
    ∀ (t : ℕ) (D : Fin t → Set 𝒰), (∀ s, MeasurableSet (D s)) →
      ∀ (A : Set (𝔐 × (ℕ → 𝒜 → 𝒴))), MeasurableSet A →
      P {ω | (∀ s : Fin t, U s ω ∈ D s) ∧ (pstar ω, fun s => Y s ω) ∈ A} =
        (∏ s : Fin t, P (U s ⁻¹' D s)) * P ((fun ω => (pstar ω, fun s => Y s ω)) ⁻¹' A)
  | 0, D, _, A, _ => by
    simp only [IsEmpty.forall_iff, true_and, univ_eq_empty, prod_empty, one_mul]
    rfl
  | t + 1, D, hD, A, hA => by
    set S : Set (𝔐 × (ℕ → 𝒜 → 𝒴) × ({s : ℕ // s ≠ t} → 𝒰)) :=
      {r | (r.1, r.2.1) ∈ A ∧ ∀ s : Fin t, r.2.2 ⟨s, s.isLt.ne⟩ ∈ D s.castSucc} with hSdef
    have hS : MeasurableSet S := by
      have h1 : MeasurableSet ((fun r : 𝔐 × (ℕ → 𝒜 → 𝒴) × ({s : ℕ // s ≠ t} → 𝒰) =>
          (r.1, r.2.1)) ⁻¹' A) :=
        hA.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h2 : MeasurableSet {r : 𝔐 × (ℕ → 𝒜 → 𝒴) × ({s : ℕ // s ≠ t} → 𝒰) |
          ∀ s : Fin t, r.2.2 ⟨s, s.isLt.ne⟩ ∈ D s.castSucc} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun s => (hD s.castSucc).preimage
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
      exact h1.inter h2
    have hset : {ω | (∀ s : Fin (t + 1), U s ω ∈ D s) ∧ (pstar ω, fun s => Y s ω) ∈ A} =
        U t ⁻¹' D (Fin.last t) ∩
          (fun ω => (pstar ω, (fun s => Y s ω), fun s : {s : ℕ // s ≠ t} => U s ω)) ⁻¹' S := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hSdef,
        Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last]
      tauto
    have hset' : (fun ω => (pstar ω, (fun s => Y s ω), fun s : {s : ℕ // s ≠ t} => U s ω)) ⁻¹' S =
        {ω | (∀ s : Fin t, U s ω ∈ D s.castSucc) ∧ (pstar ω, fun s => Y s ω) ∈ A} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hSdef]
      tauto
    rw [hset, (hfresh t).measure_inter_preimage_eq_mul _ _ (hD _) hS, hset',
      measure_randomizations_inter hU hfresh t _ (fun s => hD _) A hA, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

omit [MeasurableSpace 𝒜] [IsProbabilityMeasure P] in
-- So, on the event that the randomizations of the first `t` rounds lie in given sets, the model
-- and the outcomes keep their law.
private lemma lintegral_randomizations (hmodel : Measurable pstar) (hY : ∀ t, Measurable (Y t))
    (hU : ∀ t, Measurable (U t))
    (hfresh : ∀ t, IndepFun (U t)
      (fun ω => (pstar ω, (fun s => Y s ω), fun s : {s : ℕ // s ≠ t} => U s ω)) P)
    (t : ℕ) (D : Fin t → Set 𝒰) (hD : ∀ s, MeasurableSet (D s))
    {φ : 𝔐 × (ℕ → 𝒜 → 𝒴) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω in {ω | ∀ s : Fin t, U s ω ∈ D s}, φ (pstar ω, fun s => Y s ω) ∂P =
      (∏ s : Fin t, P (U s ⁻¹' D s)) * ∫⁻ ω, φ (pstar ω, fun s => Y s ω) ∂P := by
  have hX : Measurable fun ω => (pstar ω, fun s => Y s ω) :=
    hmodel.prodMk (measurable_pi_iff.2 hY)
  have hE : MeasurableSet {ω | ∀ s : Fin t, U s ω ∈ D s} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun s => hU s (hD s)
  have hmap : (P.restrict {ω | ∀ s : Fin t, U s ω ∈ D s}).map
      (fun ω => (pstar ω, fun s => Y s ω)) =
      (∏ s : Fin t, P (U s ⁻¹' D s)) • P.map (fun ω => (pstar ω, fun s => Y s ω)) := by
    ext A hA
    rw [Measure.map_apply hX hA, Measure.restrict_apply (hX hA), smul_apply,
      Measure.map_apply hX hA, smul_eq_mul, ← measure_randomizations_inter hU hfresh t D hD A hA]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  rw [← lintegral_map hφ hX, hmap, lintegral_smul_measure, lintegral_map hφ hX]
  rfl

omit [MeasurableSpace 𝒜] [IsProbabilityMeasure P] in
-- On the event that the outcome vectors of the first `t` rounds lie in given sets, the law of the
-- model has the density given by the conditional law of these outcomes.
private lemma lintegral_outcomes {κ : Kernel 𝔐 (𝒜 → 𝒴)} (hmodel : Measurable pstar)
    (hY : ∀ t, Measurable (Y t))
    (hiid : ∀ (n : ℕ) (B : Set 𝔐) (C : Fin n → Set (𝒜 → 𝒴)), MeasurableSet B →
      (∀ s, MeasurableSet (C s)) →
      P {ω | pstar ω ∈ B ∧ ∀ s : Fin n, Y s ω ∈ C s} = ∫⁻ p in B, ∏ s, κ p (C s) ∂P.map pstar)
    (t : ℕ) (C : Fin t → Set (𝒜 → 𝒴)) (hC : ∀ s, MeasurableSet (C s)) {g : 𝔐 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω in {ω | ∀ s : Fin t, Y s ω ∈ C s}, g (pstar ω) ∂P =
      ∫⁻ p, (∏ s, κ p (C s)) * g p ∂P.map pstar := by
  have hF : MeasurableSet {ω | ∀ s : Fin t, Y s ω ∈ C s} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun s => hY s (hC s)
  have hdens : Measurable fun p => ∏ s, κ p (C s) :=
    Finset.measurable_prod _ fun s _ => κ.measurable_coe (hC s)
  have hmap : (P.restrict {ω | ∀ s : Fin t, Y s ω ∈ C s}).map pstar =
      (P.map pstar).withDensity (fun p => ∏ s, κ p (C s)) := by
    ext B hB
    rw [Measure.map_apply hmodel hB, Measure.restrict_apply (hmodel hB), withDensity_apply _ hB,
      ← hiid t B C hB hC]
    rfl
  rw [← lintegral_map hg hmodel, hmap, lintegral_withDensity_eq_lintegral_mul _ hdens hg]
  rfl

variable [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜] {κ : Kernel 𝔐 (𝒜 → 𝒴)} [IsMarkovKernel κ]
  {R : 𝒴 → ℝ} {Astar : Ω → 𝒜}

omit [MeasurableSpace 𝒜] in
/-- **The finite Bayesian decision model from conditionally independent outcomes: for a probability
space, a measurable space of models, a finite nonempty linearly ordered set of actions, a measurable
space of outcomes, a measurable space of randomizations and a Markov kernel $\kappa$ from models to
outcome vectors, a measurable model $p^*$, measurable outcome vectors $Y_t$, randomizations $U_t$
and reward $R$ with values in an interval $[c, c + 1]$, and the first maximizer $A^*$ of the mean
rewards under $p^*$ form the finite Bayesian decision model as soon as: for every $n$, every
measurable set $B$ of models and measurable sets $C_0, \dots, C_{n-1}$ of outcome vectors,
$P(p^* \in B, Y_s \in C_s \text{ for } s < n) = \int_B \prod_{s < n} \kappa(p)(C_s) \, dP_{p^*}(p)$,
where $P_{p^*}$ is the law of $p^*$; and each $U_t$ is independent of $p^*$, of all outcome vectors
and of the randomizations of the other rounds.** The first condition says that given $p^*$ the
outcome vectors are independent with common law $\kappa(p^*)$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §2, pp. 6–7, in substance. -/
theorem of_conditionallyIID (hmodel : Measurable pstar) (hY : ∀ t, Measurable (Y t))
    (hU : ∀ t, Measurable (U t)) (hR : Measurable R) (hRc : ∃ c, ∀ y, R y ∈ Set.Icc c (c + 1))
    (hopt : ∀ ω, Astar ω = firstMaximizer (meanReward κ R (pstar ω)))
    (hiid : ∀ (n : ℕ) (B : Set 𝔐) (C : Fin n → Set (𝒜 → 𝒴)), MeasurableSet B →
      (∀ s, MeasurableSet (C s)) →
      P {ω | pstar ω ∈ B ∧ ∀ s : Fin n, Y s ω ∈ C s} = ∫⁻ p in B, ∏ s, κ p (C s) ∂P.map pstar)
    (hfresh : ∀ t, IndepFun (U t)
      (fun ω => (pstar ω, (fun s => Y s ω), fun s : {s : ℕ // s ≠ t} => U s ω)) P) :
    IsBayesianDecisionModel P κ R pstar Astar Y U where
  measurable_model := hmodel
  measurable_outcome := hY
  measurable_randomization := hU
  measurable_reward := hR
  reward_mem := hRc
  optimal_eq := hopt
  fresh t := (hfresh t).comp measurable_id
    (ψ := fun r : 𝔐 × (ℕ → 𝒜 → 𝒴) × ({s : ℕ // s ≠ t} → 𝒰) =>
      (r.1, r.2.1, fun s : Fin t => r.2.2 ⟨s, s.isLt.ne⟩))
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_pi_iff.2 fun s => (measurable_pi_apply _).comp
        (measurable_snd.comp measurable_snd))))
  sampling t := by
    have hX : Measurable fun ω => (pstar ω, fun s => Y s ω) :=
      hmodel.prodMk (measurable_pi_iff.2 hY)
    have hW : Measurable fun ω => (pstar ω, fun s : Fin t => Y s ω, fun s : Fin t => U s ω) :=
      hmodel.prodMk ((measurable_pi_iff.2 fun s : Fin t => hY s).prodMk
        (measurable_pi_iff.2 fun s : Fin t => hU s))
    have hWY := hW.prodMk (hY t)
    have hspan := IsCountablySpanning.pi fun (_ : Fin t) =>
      isCountablySpanning_measurableSet (α := 𝒜 → 𝒴)
    have hspan' := IsCountablySpanning.pi fun (_ : Fin t) =>
      isCountablySpanning_measurableSet (α := 𝒰)
    refine ext_of_generate_finite _ (generateFrom_eq_prod
      (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet
        (generateFrom_eq_prod generateFrom_pi generateFrom_pi hspan hspan')
        isCountablySpanning_measurableSet (hspan.prod hspan'))
      MeasurableSpace.generateFrom_measurableSet
      (isCountablySpanning_measurableSet.prod (hspan.prod hspan'))
      isCountablySpanning_measurableSet).symm
      ((IsPiSystem.prod MeasurableSpace.isPiSystem_measurableSet
        (isPiSystem_pi.prod isPiSystem_pi)).prod MeasurableSpace.isPiSystem_measurableSet) ?_ ?_
    · rintro _ ⟨_, ⟨B, hB, _, ⟨_, ⟨C', hC', rfl⟩, _, ⟨D', hD', rfl⟩, rfl⟩, rfl⟩, C, hC, rfl⟩
      have hC'm : ∀ s, MeasurableSet (C' s) := fun s => hC' s (Set.mem_univ s)
      have hD'm : ∀ s, MeasurableSet (D' s) := fun s => hD' s (Set.mem_univ s)
      have hC : MeasurableSet C := hC
      have hB : MeasurableSet B := hB
      have hrect : MeasurableSet (B ×ˢ (Set.univ.pi C' ×ˢ Set.univ.pi D')) :=
        hB.prod ((MeasurableSet.univ_pi hC'm).prod (MeasurableSet.univ_pi hD'm))
      -- the outcomes of the first `t + 1` rounds as one event
      have hsnoc : ∀ ω, (pstar ω ∈ B ∧ ∀ s : Fin (t + 1),
          Y s ω ∈ Fin.snoc (α := fun _ => Set (𝒜 → 𝒴)) C' C s) ↔
          pstar ω ∈ B ∧ (∀ s : Fin t, Y s ω ∈ C' s) ∧ Y t ω ∈ C := by
        intro ω
        simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
          Fin.val_last]
      -- the joint law
      rw [Measure.map_apply hWY (hrect.prod hC)]
      have hA : MeasurableSet {x : 𝔐 × (ℕ → 𝒜 → 𝒴) |
          x.1 ∈ B ∧ (∀ s : Fin t, x.2 s ∈ C' s) ∧ x.2 t ∈ C} := by
        change MeasurableSet ({x : 𝔐 × (ℕ → 𝒜 → 𝒴) | x.1 ∈ B} ∩
          ({x | ∀ s : Fin t, x.2 s ∈ C' s} ∩ {x | x.2 t ∈ C}))
        refine (measurable_fst hB).inter (MeasurableSet.inter ?_
          ((show Measurable fun x : 𝔐 × (ℕ → 𝒜 → 𝒴) => x.2 t from
            (measurable_pi_apply t).comp measurable_snd) hC))
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun s =>
          ((show Measurable fun x : 𝔐 × (ℕ → 𝒜 → 𝒴) => x.2 s from
            (measurable_pi_apply (s : ℕ)).comp measurable_snd) (hC'm s))
      have hL : (fun ω => ((pstar ω, fun s : Fin t => Y s ω, fun s : Fin t => U s ω), Y t ω)) ⁻¹'
          (B ×ˢ (Set.univ.pi C' ×ˢ Set.univ.pi D')) ×ˢ C =
          {ω | (∀ s : Fin t, U s ω ∈ D' s) ∧ (pstar ω, fun s => Y s ω) ∈
            {x : 𝔐 × (ℕ → 𝒜 → 𝒴) | x.1 ∈ B ∧ (∀ s : Fin t, x.2 s ∈ C' s) ∧ x.2 t ∈ C}} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq]
        tauto
      rw [hL, measure_randomizations_inter hU hfresh t D' hD'm _ hA]
      have hL2 : (fun ω => (pstar ω, fun s => Y s ω)) ⁻¹'
          {x : 𝔐 × (ℕ → 𝒜 → 𝒴) | x.1 ∈ B ∧ (∀ s : Fin t, x.2 s ∈ C' s) ∧ x.2 t ∈ C} =
          {ω | pstar ω ∈ B ∧ ∀ s : Fin (t + 1),
            Y s ω ∈ Fin.snoc (α := fun _ => Set (𝒜 → 𝒴)) C' C s} := by
        ext ω
        exact (hsnoc ω).symm
      have hCC : ∀ s, MeasurableSet (Fin.snoc (α := fun _ => Set (𝒜 → 𝒴)) C' C s) := by
        intro s
        induction s using Fin.lastCases with
        | last => simpa using hC
        | cast s => simpa using hC'm s
      rw [hL2, hiid (t + 1) B _ hB hCC]
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      -- the composition with the kernel
      rw [Measure.compProd_apply_prod hrect hC,
        setLIntegral_map hrect ((κ.comap Prod.fst measurable_fst).measurable_coe hC) hW]
      simp only [Kernel.comap_apply]
      have hR2 : (fun ω => (pstar ω, fun s : Fin t => Y s ω, fun s : Fin t => U s ω)) ⁻¹'
          (B ×ˢ (Set.univ.pi C' ×ˢ Set.univ.pi D')) =
          {x : 𝔐 × (ℕ → 𝒜 → 𝒴) | x.1 ∈ B ∧ ∀ s : Fin t, x.2 s ∈ C' s}.preimage
            (fun ω => (pstar ω, fun s => Y s ω)) ∩ {ω | ∀ s : Fin t, U s ω ∈ D' s} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq,
          Set.mem_inter_iff]
        tauto
      have hA' : MeasurableSet {x : 𝔐 × (ℕ → 𝒜 → 𝒴) | x.1 ∈ B ∧ ∀ s : Fin t, x.2 s ∈ C' s} := by
        change MeasurableSet ({x : 𝔐 × (ℕ → 𝒜 → 𝒴) | x.1 ∈ B} ∩
          {x | ∀ s : Fin t, x.2 s ∈ C' s})
        refine (measurable_fst hB).inter ?_
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun s =>
          ((show Measurable fun x : 𝔐 × (ℕ → 𝒜 → 𝒴) => x.2 s from
            (measurable_pi_apply (s : ℕ)).comp measurable_snd) (hC'm s))
      have hE : MeasurableSet {ω | ∀ s : Fin t, U s ω ∈ D' s} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun s => hU s (hD'm s)
      rw [hR2, ← Measure.restrict_restrict (hX hA'), ← lintegral_indicator (hX hA')]
      have hφ : Measurable ({x : 𝔐 × (ℕ → 𝒜 → 𝒴) | x.1 ∈ B ∧ ∀ s : Fin t, x.2 s ∈ C' s}.indicator
          fun x => κ x.1 C) :=
        ((κ.measurable_coe hC).comp measurable_fst).indicator hA'
      have hind : ∀ ω, ((fun ω => (pstar ω, fun s => Y s ω)) ⁻¹'
          {x : 𝔐 × (ℕ → 𝒜 → 𝒴) | x.1 ∈ B ∧ ∀ s : Fin t, x.2 s ∈ C' s}).indicator
            (fun ω => κ (pstar ω) C) ω =
          {x : 𝔐 × (ℕ → 𝒜 → 𝒴) | x.1 ∈ B ∧ ∀ s : Fin t, x.2 s ∈ C' s}.indicator
            (fun x => κ x.1 C) (pstar ω, fun s => Y s ω) := fun ω => rfl
      simp only [hind]
      rw [lintegral_randomizations hmodel hY hU hfresh t D' hD'm hφ]
      congr 1
      -- the model and the outcomes of the first `t` rounds
      have hind2 : ∀ ω, {x : 𝔐 × (ℕ → 𝒜 → 𝒴) | x.1 ∈ B ∧ ∀ s : Fin t, x.2 s ∈ C' s}.indicator
            (fun x => κ x.1 C) (pstar ω, fun s => Y s ω) =
          {ω | ∀ s : Fin t, Y s ω ∈ C' s}.indicator (fun ω => B.indicator (fun p => κ p C)
            (pstar ω)) ω := by
        intro ω
        by_cases h1 : pstar ω ∈ B <;> by_cases h2 : ∀ s : Fin t, Y s ω ∈ C' s <;>
          simp [Set.indicator, h1, h2]
      have hF : MeasurableSet {ω | ∀ s : Fin t, Y s ω ∈ C' s} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun s => hY s (hC'm s)
      simp only [hind2]
      rw [lintegral_indicator hF, lintegral_outcomes hmodel hY hiid t C' hC'm
        ((κ.measurable_coe hC).indicator hB), ← lintegral_indicator hB]
      congr 1
      funext p
      by_cases h : p ∈ B <;> simp [Set.indicator, h]
    · rw [Measure.map_apply hWY .univ, Measure.compProd_apply_univ, Measure.map_apply hW .univ]
      rfl

end Construction

end IsBayesianDecisionModel

namespace IsBayesianDecisionModel

variable [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜] [MeasurableSingletonClass 𝒜]
  {P : Measure Ω} [IsProbabilityMeasure P] {κ : Kernel 𝔐 (𝒜 → 𝒴)} [IsMarkovKernel κ]
  {R : 𝒴 → ℝ} {pstar : Ω → 𝔐} {Astar : Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰}

omit [MeasurableSingletonClass 𝒜] in
/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered
measurable set of actions, a measurable space of outcomes, a measurable space of randomizations and
a Markov kernel from models to outcome vectors, in the finite Bayesian decision model the optimal
action is a measurable function of the model.** Here $p^*$ is the model and $A^*$ the optimal
action, the first maximizer of the mean rewards under $p^*$.

Source: derived here. -/
theorem measurable_optimal_comap (hM : IsBayesianDecisionModel P κ R pstar Astar Y U) :
    Measurable[MeasurableSpace.comap pstar inferInstance] Astar := by
  have h : Astar = (firstMaximizer ∘ meanReward κ R) ∘ pstar := funext hM.optimal_eq
  rw [h]
  exact (measurable_firstMaximizer.comp (measurable_meanReward hM.measurable_reward)).comp
    (comap_measurable pstar)

omit [MeasurableSingletonClass 𝒜] in
/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered
measurable set of actions, a measurable space of outcomes, a measurable space of randomizations and
a Markov kernel from models to outcome vectors, in the finite Bayesian decision model the optimal
action is measurable.** Here $A^*$ is the optimal action, the first maximizer of the mean rewards
under the model.

Source: derived here. -/
theorem measurable_optimal (hM : IsBayesianDecisionModel P κ R pstar Astar Y U) :
    Measurable Astar :=
  hM.measurable_optimal_comap.mono hM.measurable_model.comap_le le_rfl

omit [MeasurableSpace 𝒴] [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜] [MeasurableSingletonClass 𝒜]
  [IsProbabilityMeasure P] [IsMarkovKernel κ] in
-- A reward with values in `[c, c + 1]` is bounded by `|c| + 1`.
private lemma abs_reward_le {c : ℝ} (hc : ∀ y, R y ∈ Set.Icc c (c + 1)) (y : 𝒴) :
    |R y| ≤ |c| + 1 := by
  have h1 := (hc y).1
  have h2 := (hc y).2
  have h3 := neg_abs_le c
  have h4 := le_abs_self c
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [MeasurableSpace 𝒜] [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜] [MeasurableSingletonClass 𝒜]
  [IsProbabilityMeasure P] in
-- The mean reward of an action under a model lies in `[-(|c| + 1), |c| + 1]` when the reward takes
-- values in `[c, c + 1]`.
private lemma abs_meanReward_le {c : ℝ} (hc : ∀ y, R y ∈ Set.Icc c (c + 1)) (p : 𝔐) (a : 𝒜) :
    |meanReward κ R p a| ≤ |c| + 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := κ p) (f := fun y : 𝒜 → 𝒴 => R (y a))
    (C := |c| + 1) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact abs_reward_le hc _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

omit mΩ [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜] in
-- Up to round `t`, the actions and the history are measurable for every σ-algebra that makes the
-- outcomes and the randomizations of the earlier rounds measurable.
private lemma measurable_history_of [Countable 𝒜] {A : ℕ → Ω → 𝒜}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} (m : MeasurableSpace Ω) (hφ : ∀ t, Measurable (φ t))
    (hact : ∀ t ω, A t ω = φ t (history A Y t ω, U t ω)) (t : ℕ)
    (hY : ∀ s < t, Measurable[m] (Y s)) (hU : ∀ s < t, Measurable[m] (U s)) :
    Measurable[m] (history A Y t) := by
  have he : Measurable fun p : (𝒜 → 𝒴) × 𝒜 => p.1 p.2 :=
    measurable_from_prod_countable_left fun a => measurable_pi_apply a
  have hist : ∀ s ≤ t, (∀ r < s, Measurable[m] (A r)) → Measurable[m] (history A Y s) :=
    fun s hs hA => Measurable.of_eval fun r =>
      (hA r r.isLt).prodMk (he.comp ((hY r (lt_of_lt_of_le r.isLt hs)).prodMk (hA r r.isLt)))
  have key : ∀ s ≤ t, ∀ r < s, Measurable[m] (A r) := by
    intro s
    induction s with
    | zero => intro _ r hr; exact absurd hr (Nat.not_lt_zero r)
    | succ s ih =>
      intro hs r hr
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
      · exact ih (Nat.le_of_succ_le hs) r hr
      · have hA : A r = fun ω => φ r (history A Y r ω, U r ω) := funext (hact r)
        rw [hA]
        exact (hφ r).comp ((hist r (Nat.le_of_succ_le hs) (ih (Nat.le_of_succ_le hs))).prodMk
          (hU r hs))
  exact hist t le_rfl (key t le_rfl)

variable [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered set
of actions with measurable singletons, a nonempty standard Borel space of outcomes, a measurable
space of randomizations and a Markov kernel from models to outcome vectors, in the finite Bayesian
decision model with Thompson sampling, the conditional mean of the reward of an action given the
history and the model is its mean reward under the model: for every round $t$ and action $a$, almost
surely $E[R(Y_{t,a}) \mid \mathcal F_t \vee \sigma(p^*)] = \int R(y_a) \, d\kappa(p^*)(y)$.** Here
$p^*$ is the model, $A^*$ the optimal action, $Y_t$ the outcome vector and $U_t$ the randomization
of round $t$, which form the finite Bayesian decision model with the reward $R$; Thompson sampling
plays $A_t = \varphi_t(H_t, U_t)$ with posterior probabilities
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$, where $H_t$ is the history before
round $t$ and $\mathcal F_t$ its $\sigma$-algebra.

Source: derived here. -/
theorem condExp_reward {A : ℕ → Ω → 𝒜} {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) (t : ℕ) (a : 𝒜) :
    P[fun ω => R (Y t ω a) | pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t ⊔
      MeasurableSpace.comap pstar inferInstance] =ᵐ[P] fun ω => meanReward κ R (pstar ω) a := by
  obtain ⟨c, hc⟩ := hM.reward_mem
  set W : Ω → 𝔐 × (Fin t → 𝒜 → 𝒴) × (Fin t → 𝒰) :=
    fun ω => (pstar ω, fun s : Fin t => Y s ω, fun s : Fin t => U s ω) with hWdef
  have hW : Measurable W := hM.measurable_model.prodMk
    ((Measurable.of_eval fun s : Fin t => hM.measurable_outcome s).prodMk
      (Measurable.of_eval fun s : Fin t => hM.measurable_randomization s))
  have hYt : Measurable (Y t) := hM.measurable_outcome t
  have hfa : Measurable fun y : 𝒜 → 𝒴 => R (y a) :=
    hM.measurable_reward.comp (measurable_pi_apply a)
  -- the conditional law of `Y t` given `W` is the law of the model
  have hcd : condDistrib (Y t) W P =ᵐ[P.map W] κ.comap Prod.fst measurable_fst :=
    condDistrib_ae_eq_of_measure_eq_compProd hW.aemeasurable hYt.aemeasurable (hM.sampling t)
  have hae : ∀ᵐ ω ∂P, condDistrib (Y t) W P (W ω) = κ (pstar ω) := ae_of_ae_map hW.aemeasurable hcd
  have hint : Integrable (fun ω => R (Y t ω a)) P :=
    Integrable.of_bound (hfa.comp hYt).aestronglyMeasurable (|c| + 1)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_reward_le hc _)
  have hce : P[fun ω => R (Y t ω a) | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun ω => meanReward κ R (pstar ω) a := by
    refine (condExp_ae_eq_integral_condDistrib hW hYt.aemeasurable hfa.stronglyMeasurable
      hint).trans ?_
    filter_upwards [hae] with ω hω
    rw [hω]
    rfl
  -- the history and the model are functions of `W`
  have hle : pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t ⊔
      MeasurableSpace.comap pstar inferInstance ≤ MeasurableSpace.comap W inferInstance := by
    refine sup_le ?_ ?_
    · rw [pastSigma_eq_comap_history]
      refine Measurable.comap_le ?_
      refine measurable_history_of _ hTS.1.measurable_rule hTS.1.action_eq t (fun s hs => ?_)
        (fun s hs => ?_)
      · exact ((measurable_pi_apply (⟨s, hs⟩ : Fin t)).comp (measurable_fst.comp
          measurable_snd)).comp (comap_measurable W)
      · exact ((measurable_pi_apply (⟨s, hs⟩ : Fin t)).comp (measurable_snd.comp
          measurable_snd)).comp (comap_measurable W)
    · exact (measurable_fst.comp (comap_measurable W)).comap_le
  have hg : Measurable[pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t ⊔
      MeasurableSpace.comap pstar inferInstance] fun ω => meanReward κ R (pstar ω) a :=
    ((measurable_pi_apply a).comp (measurable_meanReward hM.measurable_reward)).comp
      ((comap_measurable pstar).mono le_sup_right le_rfl)
  have hgint : Integrable (fun ω => meanReward κ R (pstar ω) a) P :=
    Integrable.of_bound (((measurable_pi_apply a).comp
      (measurable_meanReward hM.measurable_reward)).comp hM.measurable_model).aestronglyMeasurable
      (|c| + 1) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_meanReward_le hc _ _)
  refine ((condExp_condExp_of_le hle hW.comap_le).symm.trans (condExp_congr_ae hce)).trans ?_
  rw [condExp_of_stronglyMeasurable (hle.trans hW.comap_le) hg.stronglyMeasurable hgint]

/-- **For a probability space, a measurable space of models, a finite nonempty linearly ordered set
of actions with measurable singletons, a nonempty standard Borel space of outcomes, a measurable
space of randomizations and a Markov kernel from models to outcome vectors, in the finite Bayesian
decision model with Thompson sampling and features $x_a \in \mathbb R^d$ of the actions such that
for every model $p$ some $\theta_p \in \mathbb R^d$ gives
$\int R(y_a) \, d\kappa(p)(y) = \langle x_a, \theta_p \rangle$ for every action $a$: the model $p^*$
is measurable, the optimal action is a measurable function of it, the mean rewards
$m_a(p) = \int R(y_a) \, d\kappa(p)(y)$ are measurable and bounded,
$E[R(Y_{t,a}) \mid \mathcal F_t \vee \sigma(p^*)] = m_a(p^*)$ almost surely for every round $t$ and
action $a$, and every $m(p)$ is linear in the features.** Here $p^*$ is the model, $A^*$ the optimal
action, $Y_t$ the outcome vector and $U_t$ the randomization of round $t$, which form the finite
Bayesian decision model with the reward $R$; Thompson sampling plays $A_t = \varphi_t(H_t, U_t)$
with posterior probabilities $P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$, where
$H_t$ is the history before round $t$ and $\mathcal F_t$ its $\sigma$-algebra. No measurable choice
of $p \mapsto \theta_p$ is needed.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal
of Machine Learning Research 17 (2016), §6.5, Proposition 5, pp. 18–19, in substance. -/
theorem isLinearMeanModel {A : ℕ → Ω → 𝒜} {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} {d : ℕ}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) (x : 𝒜 → EuclideanSpace ℝ (Fin d))
    (hlin : ∀ p, ∃ θ : EuclideanSpace ℝ (Fin d), ∀ a, meanReward κ R p a = inner ℝ (x a) θ) :
    IsLinearMeanModel P Astar A Y R pstar (fun a p => meanReward κ R p a) x where
  measurable_model := hM.measurable_model
  measurable_optimal := hM.measurable_optimal_comap
  measurable_mean a := (measurable_pi_apply a).comp (measurable_meanReward hM.measurable_reward)
  bounded_mean := by
    obtain ⟨c, hc⟩ := hM.reward_mem
    exact ⟨|c| + 1, fun a p => abs_meanReward_le hc p a⟩
  condExp_reward t a := hM.condExp_reward hTS t a
  linear := hlin

end IsBayesianDecisionModel

end Cslib.MachineLearning.PosteriorInformationRatio
