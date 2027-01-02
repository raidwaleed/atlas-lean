/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ThompsonSamplingRegretBounds
import Mathlib.Tactic

/-!
# Tests for the regret bounds of Thompson sampling

* With two actions and rewards in $[0, 1]$, the regret of $T$ rounds is at most
  $\sqrt{T \log 2}$. This example assumes a probability measure, the two Boolean values as
  actions, a nonempty standard Borel space of outcomes, Thompson sampling with fresh randomization,
  a measurable optimal action, measurable outcomes, randomizations and reward, and a reward with
  values in $[0, 1]$.
* With full information, the regret of $T$ rounds is at most $\sqrt{T \log K / 2}$, since
  $H(A^*) \le \log K$. This example assumes a probability measure, a finite nonempty set of $K$
  actions with measurable singletons, a nonempty standard Borel space of observations, Thompson
  sampling with fresh randomization, a measurable optimal action, measurable outcomes and
  randomizations, outcomes $Y_{t,a} = (a, W_t)$ for an observation $W_t$ common to all actions,
  and a measurable reward with values in $[0, 1]$.
-/

namespace CSLibExtTest.ThompsonSamplingRegretBounds

open MeasureTheory ProbabilityTheory Real
open Cslib.MachineLearning.PosteriorInformationRatio

/-- On a probability space with the two Boolean actions, a nonempty standard Borel outcome
space, Thompson sampling with fresh randomization, measurable optimal action, outcomes,
randomizations and reward, and rewards in $[0,1]$, the Bayesian regret of $T$ rounds is at most
$\sqrt{T\log 2}$. -/
example {Ω 𝒴 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSpace 𝒰]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (P : Measure Ω) [IsProbabilityMeasure P]
    {Astar : Ω → Bool} {A : ℕ → Ω → Bool} {Y : ℕ → Ω → Bool → 𝒴} {U : ℕ → Ω → 𝒰}
    {φ : (t : ℕ) → (Fin t → Bool × 𝒴) × 𝒰 → Bool} {R : 𝒴 → ℝ}
    (hTS : IsThompsonSampling P Astar A Y U φ) (hAstar : Measurable Astar)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) (hR : Measurable R)
    (hR01 : ∀ y, R y ∈ Set.Icc 0 1) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
      √(T * log 2) := by
  have h := (hTS.integral_sum_regret_le_card hAstar hY hU hR (c := 0) (by simpa using hR01)
    T).2
  convert h using 2
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  ring

/-- On a probability space with a finite nonempty set of $K$ actions with measurable
singletons, a nonempty standard Borel observation space, Thompson sampling with fresh randomization,
measurable optimal action, outcomes and randomizations, outcomes $Y_{t,a}=(a,W_t)$ with a common
observation $W_t$, and a measurable reward in $[0,1]$, the Bayesian regret of $T$ rounds is at most
$\sqrt{T\log K/2}$. -/
example {Ω 𝒜 𝒲 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    [MeasurableSpace 𝒰] [Fintype 𝒜] [MeasurableSingletonClass 𝒜] [Nonempty 𝒜]
    [StandardBorelSpace 𝒲] [Nonempty 𝒲] (P : Measure Ω) [IsProbabilityMeasure P]
    {Astar : Ω → 𝒜} {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒜 × 𝒲} {U : ℕ → Ω → 𝒰}
    {φ : (t : ℕ) → (Fin t → 𝒜 × (𝒜 × 𝒲)) × 𝒰 → 𝒜} {R : 𝒜 × 𝒲 → ℝ}
    (hTS : IsThompsonSampling P Astar A Y U φ) (hAstar : Measurable Astar)
    (hY : ∀ s, Measurable (Y s)) (hU : ∀ s, Measurable (U s)) {W : ℕ → Ω → 𝒲}
    (hfull : ∀ s ω a, Y s ω a = (a, W s ω)) (hR : Measurable R)
    (hR01 : ∀ y, R y ∈ Set.Icc 0 1) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
      √(T * log (Fintype.card 𝒜) / 2) := by
  refine (hTS.integral_sum_regret_le_fullInfo hAstar hY hU hfull hR (c := 0)
    (by simpa using hR01) T).trans (Real.sqrt_le_sqrt ?_)
  have := optimalEntropy_le_log_card P hAstar
  gcongr

end CSLibExtTest.ThompsonSamplingRegretBounds
