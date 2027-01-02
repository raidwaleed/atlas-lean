/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SmoothRoundCoupling

/-!
# Tests for one round of the coupling of a smooth law with independent samples

The point mass $\mu$ at $0$ on a two-point set $X$ is $1$-smooth with respect to itself, so for the
constant kernel $\eta$ that draws the pair $(0, 0)$ of $X \times \{0, 1\}$, with $\sigma = 1$ and
$k = 1$ sample, there is a coupling of the pair and the sample under which the point of the pair is
the sample with probability $1$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.SmoothRoundCouplingTests

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.SmoothedAdversary

/-- For the point mass $\mu$ at $0$ on a two-point set and the constant kernel that draws the pair
$(0, 0)$, which is $1$-smooth with respect to $\mu$, some Markov kernel to pairs and one sample
makes the point of the pair equal to the sample almost surely. -/
example : ∃ ρ : Kernel Unit ((Fin 2 × Bool) × (Fin 1 → Fin 2)), IsMarkovKernel ρ ∧
    ∀ a, ρ a {p | ∀ j, p.1.1 ≠ p.2 j} = 0 := by
  obtain ⟨ρ, hρ, -, -, h⟩ := exists_roundCoupling (μ := Measure.dirac (0 : Fin 2)) one_pos le_rfl
    (Kernel.const Unit ((Measure.dirac (0 : Fin 2)).prod (Measure.dirac false)))
    (fun a E hE ↦ by simp) 1
  exact ⟨ρ, hρ, fun a ↦ le_antisymm ((h a).trans (by simp)) bot_le⟩

end CSLibExtTest.MachineLearning.SmoothRoundCouplingTests
