/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.PosteriorLaws
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Deterministic

/-!
# Thompson sampling with fresh randomization

On a probability space, let $\mathcal A$ be a finite nonempty action set with measurable singletons,
$\mathcal Y$ a nonempty standard Borel outcome space, and let the optimal action $A^*$, outcomes
$Y_t$ and randomizations $U_t$ be measurable; $H_t$ is the history of the actions played and their
outcomes before round $t$. A randomized policy plays $A_t = \varphi_t(H_t,U_t)$, where $\varphi_t$
is measurable and $U_t$ is independent of the optimal action, all outcomes and the randomizations of
earlier rounds. Under the posterior given $H_t$, the action is then independent of $(A^*,Y_t)$.
Thompson sampling also matches $P_t(A_t=a)=P_t(A^*=a)$, where $P_t$ is the conditional probability
given $H_t$, so its action has the posterior law of $A^*$ in every round.

**Setting.** As in `PosteriorLaws`, on a probability space. Independence is required only from the
randomizations of the earlier rounds, the ones that enter the history; the model of Russo and Van
Roy also makes $U_t$ independent of the later ones. The optimal action stands for the model: the
model enters the posterior laws only through $A^*$ and the outcomes.

* `IsRandomizedPolicy`, `IsThompsonSampling`: the policies; `IsRandomizedPolicy.measurable_action`.
* `IsRandomizedPolicy.isPosteriorSampling`, `IsThompsonSampling.isPosteriorSampling`: the posterior
  law of $(A_t, A^*, Y_t)$ given the history has product form, and its first marginal is the
  posterior law of $A^*$.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), Section 2 and Section 4, in substance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter CSLibExt.MachineLearning.OnlineToBatch
open scoped ENNReal

namespace Cslib.MachineLearning.PosteriorInformationRatio

variable {Ω 𝒜 𝒴 𝒰 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
  [MeasurableSpace 𝒰]

/-- **A randomized policy with fresh randomization.** Let $(\Omega, P)$ be a measure space,
$\mathcal A$, $\mathcal Y$ and $\mathcal U$ measurable spaces of actions, outcomes and
randomizations, $A^* : \Omega \to \mathcal A$ the optimal action and, for each round
$t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played,
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions and
$U_t : \Omega \to \mathcal U$ the randomization; $H_t$ is the history before round $t$. The policy
is randomized with rules $\varphi_t$ when each rule is measurable, $A_t = \varphi_t(H_t, U_t)$, and
$U_t$ is independent of $(A^*, (Y_s)_{s \ge 0}, (U_s)_{s < t})$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 2, in substance. Introduced here, as
notation: this definition. -/
structure IsRandomizedPolicy (P : Measure Ω) (Astar : Ω → 𝒜) (A : ℕ → Ω → 𝒜)
    (Y : ℕ → Ω → 𝒜 → 𝒴) (U : ℕ → Ω → 𝒰) (φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜) : Prop where
  /-- Each rule is measurable. -/
  measurable_rule : ∀ t, Measurable (φ t)
  /-- The action played is the rule applied to the history and the randomization. -/
  action_eq : ∀ t ω, A t ω = φ t (history A Y t ω, U t ω)
  /-- The randomization of a round is independent of the optimal action, of all outcomes and of
  the randomizations of the earlier rounds. -/
  indepFun : ∀ t, IndepFun (U t) (fun ω => (Astar ω, (fun s => Y s ω), fun s : Fin t => U s ω)) P

/-- **Thompson sampling.** Let $(\Omega, P)$ be a probability space, $\mathcal A$, $\mathcal Y$ and
$\mathcal U$ measurable spaces of actions, outcomes and randomizations,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played, $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions and $U_t : \Omega \to \mathcal U$ the randomization; $H_t$ is the
history before round $t$, which generates the $\sigma$-algebra $\mathcal F_t$. A randomized policy
is Thompson sampling when it matches the posterior probabilities in every round: almost surely
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$ for every action $a$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 4, in substance. Introduced here, as
notation: this definition. -/
-- `[IsProbabilityMeasure P]` restricts the definition to probability spaces, as in the model.
@[nolint unusedArguments]
def IsThompsonSampling (P : Measure Ω) [IsProbabilityMeasure P] (Astar : Ω → 𝒜)
    (A : ℕ → Ω → 𝒜) (Y : ℕ → Ω → 𝒜 → 𝒴)
    (U : ℕ → Ω → 𝒰) (φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜) : Prop :=
  IsRandomizedPolicy P Astar A Y U φ ∧
    ∀ t a, P[(A t ⁻¹' {a}).indicator 1 | pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t] =ᵐ[P]
      posteriorOptimal P Astar A Y t a

omit mΩ in
-- Up to round `t`, the actions and the history are measurable for any σ-algebra that makes the
-- outcomes and the randomizations of the earlier rounds measurable.
private lemma measurable_action_of [Countable 𝒜] [MeasurableSingletonClass 𝒜]
    (m : MeasurableSpace Ω)
    {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} (hφ : ∀ t, Measurable (φ t))
    (hact : ∀ t ω, A t ω = φ t (history A Y t ω, U t ω)) (hY : ∀ s, Measurable[m] (Y s))
    (t : ℕ) (hU : ∀ s < t, Measurable[m] (U s)) :
    (∀ s < t, Measurable[m] (A s)) ∧ Measurable[m] (history A Y t) := by
  have he : Measurable fun p : (𝒜 → 𝒴) × 𝒜 => p.1 p.2 :=
    measurable_from_prod_countable_left fun a => measurable_pi_apply a
  have hist : ∀ s, (∀ r < s, Measurable[m] (A r)) → Measurable[m] (history A Y s) :=
    fun s hA => Measurable.of_eval fun r =>
      (hA r r.isLt).prodMk (he.comp ((hY r).prodMk (hA r r.isLt)))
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
        exact (hφ r).comp ((hist r (ih (Nat.le_of_succ_le hs))).prodMk (hU r hs))
  exact ⟨key t le_rfl, hist t (key t le_rfl)⟩

/-- **For a measure space, a countable set of actions with measurable singletons, measurable spaces
of outcomes and randomizations and a randomized policy with measurable outcomes and randomizations,
every action $A_s$ is measurable.** Let $(\Omega, P)$ be a measure space, $\mathcal A$, $\mathcal Y$
and $\mathcal U$ measurable spaces of actions, outcomes and randomizations,
$A^* : \Omega \to \mathcal A$ the optimal action and, for each round $t = 0, 1, \dots$,
$A_t : \Omega \to \mathcal A$ the action played, $Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the
vector of outcomes of all actions and $U_t : \Omega \to \mathcal U$ the randomization; $H_t$ is the
history before round $t$.

Source: derived here. -/
theorem IsRandomizedPolicy.measurable_action [Countable 𝒜] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} (hπ : IsRandomizedPolicy P Astar A Y U φ)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) (s : ℕ) : Measurable (A s) :=
  (measurable_action_of mΩ hπ.measurable_rule hπ.action_eq hY (s + 1) fun r _ => hU r).1 s
    (Nat.lt_succ_self s)

variable [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜] [StandardBorelSpace 𝒴]
  [Nonempty 𝒴] {P : Measure Ω} [IsProbabilityMeasure P] {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜}
  {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰} {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜}

/-- **For a probability space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes, a randomized policy with measurable optimal action $A^*$,
outcomes and randomizations and a round $t$ in which it matches the posterior probabilities,
$P(A_t = a \mid \mathcal F_t) = P(A^* = a \mid \mathcal F_t)$ almost surely for every action $a$,
with $\mathcal F_t$ the $\sigma$-algebra generated by the history $H_t$, the round follows posterior
sampling: for almost every history, the posterior law of $(A_t, A^*, Y_t)$ is the product of its
marginals, and the action played has the posterior law of $A^*$.** Let $(\Omega, P)$ be a
probability space, $\mathcal A$ a finite nonempty set of actions with measurable singletons,
$\mathcal Y$ a nonempty standard Borel space of outcomes, $\mathcal U$ a measurable space of
randomizations, $A^* : \Omega \to \mathcal A$ the optimal action and, for each round
$t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played,
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions and
$U_t : \Omega \to \mathcal U$ the randomization; $H_t$ is the history before round $t$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 2, in substance. Derived here: the
posterior laws as conditional laws given the history. -/
theorem IsRandomizedPolicy.isPosteriorSampling (hπ : IsRandomizedPolicy P Astar A Y U φ)
    (hAstar : Measurable Astar) (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s))
    (t : ℕ) (hmatch : ∀ a, P[(A t ⁻¹' {a}).indicator 1 |
      pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t] =ᵐ[P] posteriorOptimal P Astar A Y t a) :
    IsPosteriorSampling P Astar A Y t := by
  -- measurability of the actions and of the history
  have hA : ∀ s, Measurable (A s) := hπ.measurable_action hY hU
  have hH : Measurable (history A Y t) := measurable_history hA hY t
  have hV : Measurable fun ω => (Astar ω, Y t ω) := hAstar.prodMk (hY t)
  -- the randomization of round `t` is independent of the history and of `(A*, Y_t)`
  set W : Ω → 𝒜 × (ℕ → 𝒜 → 𝒴) × (Fin t → 𝒰) :=
    fun ω => (Astar ω, (fun s => Y s ω), fun s : Fin t => U s ω) with hWdef
  have hWm : Measurable[MeasurableSpace.comap W inferInstance] W := comap_measurable W
  have hYW : ∀ s, Measurable[MeasurableSpace.comap W inferInstance] (Y s) := fun s =>
    (measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp hWm))
  have hUW : ∀ s < t, Measurable[MeasurableSpace.comap W inferInstance] (U s) := fun s hs =>
    (measurable_pi_apply (⟨s, hs⟩ : Fin t)).comp (measurable_snd.comp (measurable_snd.comp hWm))
  have hHW := (measurable_action_of _ hπ.measurable_rule hπ.action_eq hYW t hUW).2
  have hVW : Measurable[MeasurableSpace.comap W inferInstance] fun ω => (Astar ω, Y t ω) :=
    (measurable_fst.comp hWm).prodMk (hYW t)
  have hind : IndepFun (U t) (fun ω => (history A Y t ω, (Astar ω, Y t ω))) P :=
    indep_of_indep_of_le_right (hπ.indepFun t) (hHW.prodMk hVW).comap_le
  -- the posterior law in product form
  set μU := P.map (U t) with hμU
  set κV := condDistrib (fun ω => (Astar ω, Y t ω)) (history A Y t) P with hκV
  set κU : Kernel (Fin t → 𝒜 × 𝒴) 𝒜 :=
    (Kernel.deterministic id measurable_id ×ₖ Kernel.const _ μU).map (φ t) with hκU
  have hjoint : P.map (fun ω => ((history A Y t ω, (Astar ω, Y t ω)), U t ω)) =
      (P.map (history A Y t) ⊗ₘ κV).prod μU := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hH.prodMk hV).aemeasurable
      (hU t).aemeasurable).1 hind.symm, compProd_map_condDistrib hH.aemeasurable hV.aemeasurable]
  have hφ := hπ.measurable_rule t
  set F : ((Fin t → 𝒜 × 𝒴) × (𝒜 × (𝒜 → 𝒴))) × 𝒰 → (Fin t → 𝒜 × 𝒴) × (𝒜 × 𝒜 × (𝒜 → 𝒴)) :=
    fun p => (p.1.1, (φ t (p.1.1, p.2), p.1.2)) with hFdef
  have hF : Measurable F :=
    (measurable_fst.comp measurable_fst).prodMk
      ((hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))
  have hlaw : P.map (fun ω => (history A Y t ω, (A t ω, Astar ω, Y t ω))) =
      P.map (history A Y t) ⊗ₘ (κU ×ₖ κV) := by
    have hcomp : (fun ω => (history A Y t ω, (A t ω, Astar ω, Y t ω))) =
        F ∘ fun ω => ((history A Y t ω, (Astar ω, Y t ω)), U t ω) := by
      funext ω
      simp only [hFdef, Function.comp, hπ.action_eq t ω]
    rw [hcomp, ← Measure.map_map hF ((hH.prodMk hV).prodMk (hU t)), hjoint]
    ext s hs
    rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs),
      Measure.lintegral_compProd (measurable_measure_prodMk_left (hF hs)),
      Measure.compProd_apply hs]
    refine lintegral_congr fun h => ?_
    rw [Kernel.prod_apply, Measure.prod_apply_symm (measurable_prodMk_left hs)]
    refine lintegral_congr fun v => ?_
    have hm : Measurable (φ t ∘ Prod.mk (id h)) := hφ.comp measurable_prodMk_left
    rw [hκU, Kernel.map_apply _ hφ, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_map hφ measurable_prodMk_left,
      Measure.map_apply hm (measurable_prodMk_right (measurable_prodMk_left hs))]
    rfl
  have hY' : Measurable fun ω => (A t ω, Astar ω, Y t ω) := (hA t).prodMk hV
  have hae := condDistrib_ae_eq_of_measure_eq_compProd hH.aemeasurable hY'.aemeasurable hlaw
  -- probability matching for almost every history
  have hm1 : ∀ a, MeasurableSet {x : 𝒜 × 𝒜 × (𝒜 → 𝒴) | x.1 = a} := fun a =>
    measurable_fst (measurableSet_singleton a)
  have hm2 : ∀ a, MeasurableSet {x : 𝒜 × 𝒜 × (𝒜 → 𝒴) | x.2.1 = a} := fun a =>
    (measurable_fst.comp measurable_snd) (measurableSet_singleton a)
  have hmatch' : ∀ᵐ h ∂(P.map (history A Y t)), ∀ a,
      (posteriorJointLaw P Astar A Y t h).real {x | x.1 = a} =
        (posteriorJointLaw P Astar A Y t h).real {x | x.2.1 = a} := by
    refine ae_all_iff.2 fun a => ?_
    change ∀ᵐ h ∂(P.map (history A Y t)),
      ((posteriorJointLaw P Astar A Y t h) {x | x.1 = a}).toReal =
        ((posteriorJointLaw P Astar A Y t h) {x | x.2.1 = a}).toReal
    rw [ae_map_iff hH.aemeasurable (measurableSet_eq_fun
      ((posteriorJointLaw P Astar A Y t).measurable_coe (hm1 a)).ennreal_toReal
      ((posteriorJointLaw P Astar A Y t).measurable_coe (hm2 a)).ennreal_toReal)]
    have h1 := condDistrib_ae_eq_condExp (μ := P) hH hY' (hm1 a)
    have h2 := posteriorOptimal_ae_eq (P := P) (t := t) hAstar hA hY a
    have h3 := hmatch a
    rw [pastSigma_eq_comap_history] at h3
    have hpre : (fun ω => (A t ω, Astar ω, Y t ω)) ⁻¹' {x | x.1 = a} = A t ⁻¹' {a} := by
      ext ω
      simp
    rw [hpre] at h1
    filter_upwards [h1, h2, h3] with ω e1 e2 e3
    change (condDistrib (fun ω => (A t ω, Astar ω, Y t ω)) (history A Y t) P
      (history A Y t ω)).real {x | x.1 = a} = (condDistrib (fun ω => (A t ω, Astar ω, Y t ω))
        (history A Y t) P (history A Y t ω)).real {x | x.2.1 = a}
    rw [e1]
    exact e3.trans e2
  filter_upwards [hae, hmatch'] with h hh hm
  rw [posteriorJointLaw] at hm ⊢
  rw [hh] at hm ⊢
  have : IsProbabilityMeasure (κU h) := by
    rw [hκU, Kernel.map_apply _ hφ]
    infer_instance
  refine ⟨?_, ?_⟩
  · rw [Kernel.prod_apply, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ,
      one_smul, one_smul]
  · refine Measure.ext_of_measureReal_singleton fun a => ?_
    have hm2' : Measurable fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => x.2.1 := measurable_fst.comp measurable_snd
    rw [map_measureReal_apply measurable_fst (measurableSet_singleton a),
      map_measureReal_apply hm2' (measurableSet_singleton a)]
    exact hm a

/-- **For a probability space, a finite nonempty set of actions with measurable singletons, a
nonempty standard Borel space of outcomes and Thompson sampling with fresh randomization and
measurable optimal action $A^*$, outcomes and randomizations, every round $t$ follows posterior
sampling: for almost every history, the posterior law of $(A_t, A^*, Y_t)$ given the history is the
product of its marginals, and the action played has the posterior law of $A^*$.** Let $(\Omega, P)$
be a probability space, $\mathcal A$ a finite nonempty set of actions with measurable singletons,
$\mathcal Y$ a nonempty standard Borel space of outcomes, $\mathcal U$ a measurable space of
randomizations, $A^* : \Omega \to \mathcal A$ the optimal action and, for each round
$t = 0, 1, \dots$, $A_t : \Omega \to \mathcal A$ the action played,
$Y_t : \Omega \to \mathcal Y^{\mathcal A}$ the vector of outcomes of all actions and
$U_t : \Omega \to \mathcal U$ the randomization; $H_t$ is the history before round $t$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Sections 2 and 4, in substance. -/
theorem IsThompsonSampling.isPosteriorSampling (hTS : IsThompsonSampling P Astar A Y U φ)
    (hAstar : Measurable Astar) (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s))
    (t : ℕ) : IsPosteriorSampling P Astar A Y t :=
  hTS.1.isPosteriorSampling hAstar hY hU t (hTS.2 t)

end Cslib.MachineLearning.PosteriorInformationRatio
