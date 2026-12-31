/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.DistributionalBellmanCramer
import Mathlib.Tactic

/-!
# Tests for the distributional Bellman operator in the Cramér distance

For finite sets of states and actions, the states forming a measurable space with measurable
singletons, every reward–transition kernel and every stochastic policy:

* with $\gamma = 1/4$ the images of two return-distribution functions under the distributional
  Bellman operator are at most half as far apart in the supremum Cramér metric;
* with $\gamma = 0$ the images of any two return-distribution functions are at supremum Cramér
  distance $0$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.DistributionalBellmanCramerTests

open MeasureTheory Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.QuantileFixedPoint
  Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution
  Cslib.Algorithms.Lean.MarkovDecision.DistributionalBellmanCramer
open scoped ENNReal

variable {X A : Type*} [MeasurableSpace X] [Fintype X] [Fintype A] [MeasurableSingletonClass X]

/-- **For finite sets of states and actions, the states forming a measurable space with measurable
singletons, every reward–transition kernel and every stochastic policy, the distributional Bellman
operator with discount $1/4$ at most halves the supremum Cramér distance between two
return-distribution functions.** -/
example (κ : RewardTransitionKernel X A) (π : Simplex.StochasticPolicy X A)
    (η μ : ReturnDistribution X A) :
    supCramerDistance (distBellman κ π (1 / 4) η) (distBellman κ π (1 / 4) μ) ≤
      ENNReal.ofReal (1 / 2) * supCramerDistance η μ := by
  have h := supCramerDistance_distBellman_le κ π (γ := 1 / 4) (by norm_num) η μ
  have e : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [e] at h

/-- **For finite sets of states and actions, the states forming a measurable space with measurable
singletons, every reward–transition kernel and every stochastic policy, the distributional Bellman
operator with discount $0$ sends any two return-distribution functions to functions at supremum
Cramér distance $0$.** -/
example (κ : RewardTransitionKernel X A) (π : Simplex.StochasticPolicy X A)
    (η μ : ReturnDistribution X A) :
    supCramerDistance (distBellman κ π 0 η) (distBellman κ π 0 μ) = 0 := by
  have h := supCramerDistance_distBellman_le κ π le_rfl η μ
  simpa using h

end CSLibExtTest.Algorithms.Lean.MDP.DistributionalBellmanCramerTests
