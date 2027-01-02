/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.StochasticApproximation.SampledQLearningNoise

/-!
# Tests for the noise of sampled Q-learning

* With $\gamma = 0$ the centred target is the reward minus its mean. The example assumes nothing.
* With one available action $a(s)$ at each state, the maximum over the available actions is the
  value of that action. The example assumes nothing.
* The noise of sampled TD(0), with the value at the next state as summary, is centred noise with
  envelope $2\sigma^2 + 2\|V\|^2$. The example assumes a finite set of states with measurable
  singletons, a reward with a finite second moment, $0 \le \gamma \le 1$, a $\mathcal G$-measurable
  value $V$ and a sample independent of $\mathcal G$.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.SampledQLearningNoise

open MeasureTheory ProbabilityTheory Set
open Cslib.MachineLearning.StochasticApproximation.SampledNoise
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging (IsCenteredNoise)

/-- With $\gamma = 0$ the centred target is the reward minus its mean. -/
example {P S : Type} [Fintype S] [MeasurableSpace S] (κ : Measure (ℝ × S))
    (g : (P → ℝ) → S → ℝ) (q : P → ℝ) (z : ℝ × S) :
    centredTarget κ 0 g q z = z.1 - ∫ x, x.1 ∂κ := by
  simp [centredTarget]

/-- With one available action $a(s)$ at each state, the maximum over the available actions is the
value of that action. -/
example {S A : Type} [Fintype S] [MeasurableSpace S] (a : S → A)
    (q : {p : S × A // p.2 ∈ ({a p.1} : Finset A)} → ℝ) (s : S) :
    maxAvailable (fun s ↦ {a s}) (fun _ ↦ Finset.singleton_nonempty _) q s =
      q ⟨(s, a s), Finset.mem_singleton_self _⟩ := by
  unfold maxAvailable
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun b _ ↦ ?_
    obtain ⟨b, hb⟩ := b
    rw [Finset.mem_singleton] at hb
    subst hb
    exact le_rfl
  · exact Finset.le_sup' (fun b : {x // x ∈ ({a s} : Finset A)} ↦ q ⟨(s, b.1), b.2⟩)
      (Finset.mem_attach _ ⟨a s, Finset.mem_singleton_self _⟩)

/-- The noise of sampled TD(0) is centred noise with envelope $2\sigma^2 + 2\|V\|^2$. -/
example {S Ω : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Measure (ℝ × S)} [IsProbabilityMeasure κ] {𝒢 m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ m0) {V : Ω → S → ℝ} (hV : Measurable[𝒢] V)
    {R : Ω → ℝ} {Y : Ω → S} (hRY : Measurable fun ω ↦ (R ω, Y ω))
    (hlaw : μ.map (fun ω ↦ (R ω, Y ω)) = κ)
    (hind : Indep 𝒢 (MeasurableSpace.comap (fun ω ↦ (R ω, Y ω)) inferInstance) μ)
    (h2 : Integrable (fun z : ℝ × S ↦ z.1 ^ 2) κ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsCenteredNoise 𝒢 μ (fun ω ↦ centredTarget κ γ (fun v s ↦ v s) (V ω) (R ω, Y ω))
      (fun ω ↦ 2 * ∫ z, (z.1 - ∫ x, x.1 ∂κ) ^ 2 ∂κ + 2 * ‖V ω‖ ^ 2) :=
  isCenteredNoise_centredTarget h𝒢 hV hRY hlaw hind h2 hγ0 hγ1 (fun s ↦ measurable_pi_apply s)
    fun v s ↦ by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v s

end CSLibExtTest.MachineLearning.StochasticApproximation.SampledQLearningNoise
