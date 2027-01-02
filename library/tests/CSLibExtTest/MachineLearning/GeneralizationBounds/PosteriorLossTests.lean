/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.PosteriorLoss
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.NormNum

/-!
# Tests for the loss of a posterior

* A posterior concentrated at one hypothesis $h_0$ has the loss of $h_0$.
* For the hypotheses and examples $\{0, 1\}$, the loss $1$ for a wrong guess and $0$ for a right
  one, and the posterior giving weight $1/2$ to each hypothesis, the loss of the posterior is $1/2$
  on every example; its generalization loss under every law of examples lies in $[0, 1]$, and its
  generalization and training losses are the means of those of the two hypotheses.

The last example assumes a law of examples and a sample of size $m \ge 1$; every other hypothesis
is proved.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.PosteriorLossTests

open MeasureTheory Set CSLibExt.MachineLearning.GeneralizationBounds

-- The loss `1` for a wrong guess and `0` for a right one.
private def guessLoss (h z : Bool) : ℝ := if h = z then 0 else 1


/-- A posterior concentrated at one hypothesis $h_0$ has the loss of $h_0$ on every example. -/
example (h₀ z : Bool) : posteriorLoss guessLoss (Measure.dirac h₀) z = guessLoss h₀ z := by
  simp [posteriorLoss]

/-- With weight $1/2$ on each hypothesis, the loss of the posterior is $1/2$ on every example. -/
example (z : Bool) : posteriorLoss guessLoss (PMF.uniformFintype Bool).toMeasure z = 1 / 2 := by
  rw [posteriorLoss, PMF.integral_eq_sum]
  cases z <;> simp [guessLoss, Fintype.card_bool, one_div]

/-- With weight $1/2$ on each hypothesis, the generalization loss under every law $D$ of examples
lies in $[0, 1]$ and is the mean of the expected risks of the two hypotheses, and the training loss
on every sample $S$ of size $m \ge 1$ is the mean of their empirical risks. -/
example (D : Measure Bool) [IsProbabilityMeasure D] {m : ℕ} [NeZero m] (S : Fin m → Bool) :
    risk (posteriorLoss guessLoss) D (PMF.uniformFintype Bool).toMeasure ∈ Icc 0 1 ∧
      risk (posteriorLoss guessLoss) D (PMF.uniformFintype Bool).toMeasure =
        ∫ h, risk guessLoss D h ∂(PMF.uniformFintype Bool).toMeasure ∧
      empiricalRisk (posteriorLoss guessLoss) S (PMF.uniformFintype Bool).toMeasure =
        ∫ h, empiricalRisk guessLoss S h ∂(PMF.uniformFintype Bool).toMeasure := by
  have hℓ : Measurable (Function.uncurry guessLoss) := .of_discrete
  have hℓ01 : ∀ h z, guessLoss h z ∈ Icc 0 1 := fun h z ↦ by
    unfold guessLoss
    split_ifs <;> norm_num
  exact ⟨risk_posteriorLoss_mem_Icc hℓ hℓ01 D (PMF.uniformFintype Bool).toMeasure,
    risk_posteriorLoss hℓ hℓ01 D (PMF.uniformFintype Bool).toMeasure,
    empiricalRisk_posteriorLoss hℓ hℓ01 (PMF.uniformFintype Bool).toMeasure S⟩

end CSLibExtTest.MachineLearning.GeneralizationBounds.PosteriorLossTests
