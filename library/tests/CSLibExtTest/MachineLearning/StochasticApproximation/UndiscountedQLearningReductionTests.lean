/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.StochasticApproximation.UndiscountedQLearningReduction

/-!
# Tests for undiscounted Q-learning on the nonterminal pairs

* With one available action $a(s)$ at each state, the minimum over the available actions is the
  value of that action. The example assumes nothing.
* Noise equal almost everywhere to centred noise is centred noise. The example assumes centred
  noise $w$ and $w' = w$ almost everywhere.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.UndiscountedQLearningReduction

open MeasureTheory
open Cslib.MachineLearning.StochasticApproximation.QLearning
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging (IsCenteredNoise)

/-- With one available action $a(s)$ at each state, the minimum over the available actions is the
value of that action. -/
example {S A : Type} (a : S → A) (q : {p : S × A // p.2 ∈ ({a p.1} : Finset A)} → ℝ) (s : S) :
    minAvailable (fun s ↦ {a s}) (fun _ ↦ Finset.singleton_nonempty _) q s =
      q ⟨(s, a s), Finset.mem_singleton_self _⟩ := by
  unfold minAvailable
  apply le_antisymm
  · exact Finset.inf'_le (fun b : {x // x ∈ ({a s} : Finset A)} ↦ q ⟨(s, b.1), b.2⟩)
      (Finset.mem_attach _ ⟨a s, Finset.mem_singleton_self _⟩)
  · refine Finset.le_inf' _ _ fun b _ ↦ ?_
    obtain ⟨b, hb⟩ := b
    rw [Finset.mem_singleton] at hb
    subst hb
    exact le_rfl

/-- Noise equal almost everywhere to centred noise is centred noise. -/
example {Ω : Type} {𝒢 m0 : MeasurableSpace Ω} {μ : Measure Ω} {w w' B : Ω → ℝ}
    (hw : IsCenteredNoise 𝒢 μ w B) (h : w =ᵐ[μ] w') : IsCenteredNoise 𝒢 μ w' B :=
  isCenteredNoise_congr_ae hw h

end CSLibExtTest.MachineLearning.StochasticApproximation.UndiscountedQLearningReduction
