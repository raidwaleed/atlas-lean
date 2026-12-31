/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ContextualBanditProtocol
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tests for the expected regret in contextual bandits

* A rule that plays a fixed arm $b$ in every round has regret $0$ against the class of the
  constant policy $b$.
* The regret against the empty class is $0$.

Each example states its assumptions in its docstring.
-/

namespace CSLibExtTest.MachineLearning.Bandit.ContextualBanditProtocol

open Cslib.MachineLearning.Bandit.ContextualBandit MeasureTheory Finset

/-- For a measurable space of contexts, a countable set of arms with measurable singletons, a
measurable space of learner's randomness with a probability measure $\nu$, a probability measure
$P$ on the pairs of a context and a reward vector under which every reward lies in $[0, 1]$, and an
arm $b$, the rule that plays $b$ in every round has regret $0$ over $T$ rounds against the class
whose only policy is the constant policy $b$. -/
example {𝒳 A U : Type} [MeasurableSpace 𝒳] [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] [MeasurableSpace U] (P : Measure (𝒳 × (A → ℝ)))
    [IsProbabilityMeasure P] (hP : ∀ p : 𝒳 × (A → ℝ), ∀ a, p.2 a ∈ Set.Icc (0 : ℝ) 1)
    (ν : Measure U) [IsProbabilityMeasure ν] (b : A) (T : ℕ) :
    regret P ν (fun _ _ _ _ => b) {fun _ => b} T = 0 := by
  rw [regret_eq (ae_of_all _ hP) ν _ (Set.singleton_nonempty _) T]
  have hR : ⨆ h : ({fun _ => b} : Set (𝒳 → A)), policyReward P h = policyReward P (fun _ => b) :=
    by simp
  have hint : ∀ t, Integrable (fun ω : (ℕ → 𝒳 × (A → ℝ)) × U => (ω.1 t).2 b) (runLaw P ν) := by
    intro t
    have hm : Measurable fun ω : (ℕ → 𝒳 × (A → ℝ)) × U => (ω.1 t).2 b :=
      (measurable_pi_apply b).comp (measurable_snd.comp
        ((measurable_pi_apply t).comp measurable_fst))
    refine Integrable.of_bound (C := 1) hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hP _ b).1]
    exact (hP _ b).2
  have hE : expectedReward P ν (fun _ _ _ _ => b) T = T * policyReward P (fun _ => b) := by
    simp only [expectedReward, totalReward, arm]
    rw [integral_finsetSum _ fun t _ => hint t]
    have ht : ∀ t, ∫ ω, (ω.1 t).2 b ∂runLaw P ν = policyReward P (fun _ => b) := by
      intro t
      have h1 : ∫ ω, (ω.1 t).2 b ∂runLaw P ν =
          ∫ o, (o t).2 b ∂(Measure.infinitePi fun _ : ℕ => P) := by
        rw [runLaw, integral_fun_fst (f := fun o : ℕ → 𝒳 × (A → ℝ) => (o t).2 b), probReal_univ,
          one_smul]
      rw [h1, policyReward]
      calc ∫ o, (o t).2 b ∂(Measure.infinitePi fun _ : ℕ => P)
          = ∫ p, p.2 b ∂((Measure.infinitePi fun _ : ℕ => P).map fun o => o t) :=
            (integral_map (φ := fun o : ℕ → 𝒳 × (A → ℝ) => o t)
              (f := fun p : 𝒳 × (A → ℝ) => p.2 b) (measurable_pi_apply t).aemeasurable
              ((measurable_pi_apply b).comp measurable_snd).aestronglyMeasurable).symm
        _ = ∫ p, p.2 b ∂P := by rw [Measure.infinitePi_map_eval]
    simp [ht]
  rw [hR, hE, sub_self]

/-- For a probability measure $P$ on the pairs of a context and a reward vector, a probability
measure $\nu$ on the learner's randomness and every decision rule, the regret against the empty
class of policies is $0$. -/
example {𝒳 A U : Type} [MeasurableSpace 𝒳] [MeasurableSpace U] (P : Measure (𝒳 × (A → ℝ)))
    [IsProbabilityMeasure P] (ν : Measure U) (β : (t : ℕ) → (Fin t → 𝒳 × A × ℝ) → 𝒳 → U → A)
    (T : ℕ) : regret P ν β ∅ T = 0 := by
  simp [regret]

end CSLibExtTest.MachineLearning.Bandit.ContextualBanditProtocol
