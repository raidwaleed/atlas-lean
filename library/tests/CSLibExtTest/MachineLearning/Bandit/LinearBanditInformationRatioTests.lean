/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.LinearBanditInformationRatio
import Mathlib.Tactic

/-!
# Tests for the information ratio bound for linear bandits

* Labeling the actions by the standard basis vectors of $\mathbb{R}^K$, with the mean rewards as
  coordinates, makes every model with bounded measurable mean rewards linear; Thompson sampling
  then has information ratio at most $K / 2$ in every round, through the linear bound. This example
  assumes a probability measure, a finite nonempty set of actions with measurable singletons, a
  nonempty standard Borel space of outcomes, Thompson sampling with fresh randomization, measurable
  outcomes, randomizations and reward, a reward with values in $[0, 1]$, a measurable model $p^*$,
  an optimal action measurable for the $\sigma$-algebra of $p^*$, mean rewards $m_a$ that are
  measurable and bounded, and $\mathbb{E}[R(Y_{t,a}) \mid \mathcal F_t \vee \sigma(p^*)] = m_a(p^*)$
  almost surely for every round $t$ and action $a$.
* The linear bound for Thompson sampling in every round. This example assumes a probability
  measure, a finite nonempty set of actions with measurable singletons, a nonempty standard Borel
  space of outcomes, Thompson sampling with fresh randomization, measurable outcomes,
  randomizations and reward, a reward with values in $[0, 1]$, and a model with linear mean rewards
  in $\mathbb{R}^d$.
-/

namespace CSLibExtTest.LinearBanditInformationRatio

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.PosteriorInformationRatio CSLibExt.MachineLearning.OnlineToBatch

/-- On a probability space with finite nonempty actions with measurable singletons and a
nonempty standard Borel outcome space, suppose Thompson sampling uses fresh randomization; outcomes,
randomizations and a reward in $[0,1]$ are measurable; the random model $p^*$ is measurable; $A^*$
is measurable with respect to $p^*$; the mean functions $m_a$ are measurable and uniformly bounded;
and $E[R(Y_{t,a})\mid\mathcal F_t\vee\sigma(p^*)]=m_a(p^*)$ almost surely. Labeling the actions by
the standard basis of $\mathbb R^K$ makes the model linear and gives information ratio at most
$K/2$ in every round. -/
example {Ω 𝒜 𝒴 𝒰 𝔐 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒰] [MeasurableSpace 𝔐] [Fintype 𝒜] [MeasurableSingletonClass 𝒜]
    [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} {R : 𝒴 → ℝ} {pstar : Ω → 𝔐} {m : 𝒜 → 𝔐 → ℝ}
    (hTS : IsThompsonSampling P Astar A Y U φ)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) (hR : Measurable R)
    (hR01 : ∀ y, R y ∈ Set.Icc 0 1) (hp : Measurable pstar)
    (hopt : Measurable[MeasurableSpace.comap pstar inferInstance] Astar)
    (hm : ∀ a, Measurable (m a)) (hmb : ∃ C, ∀ a p, |m a p| ≤ C)
    (hce : ∀ t a, P[fun ω => R (Y t ω a) | pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) t ⊔
      MeasurableSpace.comap pstar inferInstance] =ᵐ[P] fun ω => m a (pstar ω)) (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤
      ENNReal.ofReal (Fintype.card 𝒜 / 2) := by
  have hM : IsLinearMeanModel P Astar A Y R pstar m
      (fun a => EuclideanSpace.single (Fintype.equivFin 𝒜 a) (1 : ℝ)) :=
    { measurable_model := hp
      measurable_optimal := hopt
      measurable_mean := hm
      bounded_mean := hmb
      condExp_reward := hce
      linear := fun p => ⟨WithLp.toLp 2 fun k => m ((Fintype.equivFin 𝒜).symm k) p, fun a => by
        simp [EuclideanSpace.inner_single_left]⟩ }
  exact hTS.posteriorInfoRatio_le_dim_div_two hM hY hU hR (c := 0)
    (by simpa using hR01) t

/-- On a probability space with finite nonempty actions with measurable singletons and a
nonempty standard Borel outcome space, suppose Thompson sampling uses fresh randomization; outcomes,
randomizations and a reward in $[0,1]$ are measurable; and a measurable random model has bounded
measurable mean rewards that are conditionally correct given the history and model and linear in
fixed features in $\mathbb R^d$. Then the information ratio is at most $d/2$ in every round. -/
example {Ω 𝒜 𝒴 𝒰 𝔐 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒰] [MeasurableSpace 𝔐] [Fintype 𝒜] [MeasurableSingletonClass 𝒜]
    [Nonempty 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {U : ℕ → Ω → 𝒰}
    {φ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) × 𝒰 → 𝒜} {R : 𝒴 → ℝ} {pstar : Ω → 𝔐} {m : 𝒜 → 𝔐 → ℝ}
    {d : ℕ} {x : 𝒜 → EuclideanSpace ℝ (Fin d)} (hTS : IsThompsonSampling P Astar A Y U φ)
    (hM : IsLinearMeanModel P Astar A Y R pstar m x)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) (hR : Measurable R)
    (hR01 : ∀ y, R y ∈ Set.Icc 0 1) (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (d / 2) :=
  hTS.posteriorInfoRatio_le_dim_div_two hM hY hU hR (c := 0) (by simpa using hR01) t

end CSLibExtTest.LinearBanditInformationRatio
