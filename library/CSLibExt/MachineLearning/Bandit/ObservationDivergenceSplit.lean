/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.PosteriorInfoGainIdentity
public import MathlibExt.InformationTheory.ConditionalKLDivergence

/-!
# Divergence of the observation split over the action played

Let $\mathcal A$ be a finite set of actions with measurable singletons and $\mathcal Y$ a measurable
space of outcomes. For a probability measure on draws of the action played, the optimal action and
the outcome vector in which the action played is independent of the rest and has the law of the
optimal action, the Kullback–Leibler divergence $D$ of the law of the observation given the optimal
action $b$ from the law of the observation splits over the action played:

$$D(\mathcal L(Z \mid A^* = b) \,\|\, \mathcal L(Z)) = \sum_a \alpha_a D(Q_{a \mid b} \,\|\, Q_a),$$

where $Z = (A, Y_A)$ is the observation, $\alpha_a$ the probability that $a$ is optimal, and $Q_a$
and $Q_{a \mid b}$ are the laws of $Y_a$ and of $Y_a$ given $A^* = b$. The identity holds in
$[0, \infty]$, by the chain rule of `ConditionalKLDivergence` over the action played.

* `klDiv_map_drawObs_cond`: the identity.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), Section 6.1, the proof of Proposition 2, and Section 3,
  Fact 5, in substance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Cslib.MachineLearning.PosteriorInformationRatio

variable {𝒜 𝒴 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
  [MeasurableSingletonClass 𝒜]

omit [Fintype 𝒜] [MeasurableSingletonClass 𝒜] in
-- Conditioning a product on an event of the second factor conditions the second factor.
private lemma prod_cond_univ_prod {β : Type*} [MeasurableSpace β] (μ : Measure 𝒜)
    [IsProbabilityMeasure μ] (ν : Measure β) [IsFiniteMeasure ν] {T : Set β}
    (hT : MeasurableSet T) : (μ.prod ν)[|Set.univ ×ˢ T] = μ.prod (ν[|T]) := by
  refine (Measure.prod_eq fun s u hs hu => ?_).symm
  rw [cond_apply (MeasurableSet.univ.prod hT), cond_apply hT, Set.prod_inter_prod,
    Set.univ_inter, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
  ring

omit [Fintype 𝒜] in
-- The kernel of the outcome of each action under a finite law is finite.
private lemma isFiniteKernel_evalKernel [Countable 𝒜] (ν : Measure (𝒜 × (𝒜 → 𝒴)))
    [IsFiniteMeasure ν] :
    IsFiniteKernel (Kernel.ofFunOfCountable fun a => ν.map fun v => v.2 a) := by
  refine ⟨⟨ν Set.univ, measure_lt_top _ _, fun a => ?_⟩⟩
  change (ν.map fun v => v.2 a) Set.univ ≤ _
  have hm : Measurable fun v : 𝒜 × (𝒜 → 𝒴) => v.2 a := (measurable_pi_apply a).comp measurable_snd
  rw [Measure.map_apply hm MeasurableSet.univ]
  rfl

omit [Fintype 𝒜] in
-- The observation of a draw in product form is a composition product over the action played.
private lemma map_drawObs_prod [Countable 𝒜] (μ : Measure 𝒜)
    (ν : Measure (𝒜 × (𝒜 → 𝒴))) [IsFiniteMeasure ν]
    [IsSFiniteKernel (Kernel.ofFunOfCountable fun a => ν.map fun v => v.2 a)] :
    (μ.prod ν).map drawObs =
      μ ⊗ₘ Kernel.ofFunOfCountable fun a => ν.map fun v => v.2 a := by
  have hd : Measurable (drawObs (𝒜 := 𝒜) (𝒴 := 𝒴)) := by
    have he : Measurable fun p : (𝒜 → 𝒴) × 𝒜 => p.1 p.2 :=
      measurable_from_prod_countable_left fun a => measurable_pi_apply a
    exact measurable_fst.prodMk (he.comp ((measurable_snd.comp measurable_snd).prodMk
      measurable_fst))
  ext s hs
  rw [Measure.map_apply hd hs, Measure.prod_apply (hd hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a => ?_
  change _ = (ν.map fun v => v.2 a) (Prod.mk a ⁻¹' s)
  have hm : Measurable fun v : 𝒜 × (𝒜 → 𝒴) => v.2 a := (measurable_pi_apply a).comp measurable_snd
  rw [Measure.map_apply hm (measurable_prodMk_left hs)]
  rfl

/-- **For a finite set $\mathcal A$ of actions with measurable singletons, a measurable space
$\mathcal Y$ of outcomes, a probability measure $\kappa$ on draws $(a, b, y)$ of the action played,
the optimal action and the outcome vector, equal to the product of its marginals on $a$ and on
$(b, y)$, and whose marginal on $a$ equals its marginal on $b$, and for every $b$:
$D(\mathcal L(Z \mid A^*=b) \| \mathcal L(Z)) = \sum_a \kappa(A^*=a) D(Q_{a \mid b} \| Q_a)$ in
$[0, \infty]$, where $Z = (a, y_a)$ is the observation of a draw, $Q_a$ and $Q_{a \mid b}$ are the
laws under $\kappa$ of $y_a$ and of $y_a$ given that the optimal action is $b$, and $D$ is the
Kullback–Leibler divergence.** On a null conditioning event the conditioned measures are zero; there
$D$ is the divergence of finite measures, and both sides are $1$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.1, the proof of Proposition 2, in
substance. Derived here: the statement for one law, in $[0, \infty]$. -/
theorem klDiv_map_drawObs_cond (κ : Measure (𝒜 × 𝒜 × (𝒜 → 𝒴)))
    [IsProbabilityMeasure κ] (hprod : κ = (κ.map Prod.fst).prod (κ.map Prod.snd))
    (hmatch : κ.map Prod.fst = κ.map fun x => x.2.1) (b : 𝒜) :
    klDiv ((κ[|{x | x.2.1 = b}]).map drawObs) (κ.map drawObs) =
      ∑ a, κ {x | x.2.1 = a} *
        klDiv ((κ[|{x | x.2.1 = b}]).map fun x => x.2.2 a) (κ.map fun x => x.2.2 a) := by
  have hT : MeasurableSet {v : 𝒜 × (𝒜 → 𝒴) | v.1 = b} :=
    measurable_fst (measurableSet_singleton b)
  have hS : {x : 𝒜 × 𝒜 × (𝒜 → 𝒴) | x.2.1 = b} = Set.univ ×ˢ {v | v.1 = b} := by
    ext x
    simp
  have hκc : κ[|{x | x.2.1 = b}] =
      (κ.map Prod.fst).prod ((κ.map Prod.snd)[|{v | v.1 = b}]) := by
    rw [hS, ← prod_cond_univ_prod (κ.map Prod.fst) (κ.map Prod.snd) hT]
    conv_lhs => rw [hprod]
  have hκ : κ.map drawObs = ((κ.map Prod.fst).prod (κ.map Prod.snd)).map drawObs := by
    conv_lhs => rw [hprod]
  have := isFiniteKernel_evalKernel (κ.map Prod.snd)
  have := isFiniteKernel_evalKernel ((κ.map Prod.snd)[|{v | v.1 = b}])
  rw [hκc, hκ, map_drawObs_prod, map_drawObs_prod, klDiv_compProd_eq_lintegral,
    lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hm : Measurable fun v : 𝒜 × (𝒜 → 𝒴) => v.2 a := (measurable_pi_apply a).comp measurable_snd
  have h1 : (κ.map Prod.fst) {a} = κ {x | x.2.1 = a} := by
    have hm2 : Measurable fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => x.2.1 := measurable_fst.comp measurable_snd
    rw [hmatch, Measure.map_apply hm2 (measurableSet_singleton a)]
    rfl
  have h2 : ((κ.map Prod.fst).prod ((κ.map Prod.snd)[|{v | v.1 = b}])).map (fun x => x.2.2 a) =
      ((κ.map Prod.snd)[|{v | v.1 = b}]).map fun v => v.2 a := by
    rw [show (fun x : 𝒜 × 𝒜 × (𝒜 → 𝒴) => x.2.2 a) = (fun v => v.2 a) ∘ Prod.snd from rfl,
      ← Measure.map_map hm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have h3 : κ.map (fun x => x.2.2 a) = (κ.map Prod.snd).map fun v => v.2 a := by
    rw [Measure.map_map hm measurable_snd]
    rfl
  rw [h1, h2, h3, mul_comm]
  rfl


end Cslib.MachineLearning.PosteriorInformationRatio
