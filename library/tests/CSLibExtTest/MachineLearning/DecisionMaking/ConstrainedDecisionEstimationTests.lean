/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DecisionMaking.ConstrainedDecisionEstimation
import Mathlib.Tactic

/-!
# Tests for the constrained decision-estimation coefficient of Gaussian bandits

* With two arms and the radius $\varepsilon = 1/8$, the constrained coefficient of the Gaussian
  bandits with unit variance and means in $[0, 1]$ is at least $1/8$. This example assumes nothing:
  the class and the radius are given explicitly.
* The lower bound for any number $K \ge 2$ of arms and any radius $\varepsilon > 0$ with
  $\varepsilon \sqrt{2K} \le 1/2$. This example assumes these two conditions.
* The Gaussian bandit with all means $1/2$ has mean reward $1/2$ on every arm and lies in the class.
  This example assumes a number $K$ of arms.
-/

namespace CSLibExtTest.ConstrainedDecisionEstimation

open Cslib.MachineLearning.DecisionMaking

/-- With two arms and the radius $1/8$, the constrained decision-estimation coefficient of the class
of Gaussian bandits with unit variance and means in $[0, 1]$ is at least $1/8$. -/
example : (1 / 8 : ℝ) ≤ constrainedDec (1 / 8) (gaussianBanditClass 2) := by
  have h := mul_sqrt_le_constrainedDec_gaussianBanditClass (K := 2) le_rfl (ε := 1 / 8)
    (by norm_num) (by
      rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num)
  have hs : √(((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
  rw [hs, mul_one] at h
  exact h

/-- For $K \ge 2$ arms and a radius $\varepsilon > 0$ with $\varepsilon \sqrt{2K} \le 1/2$, the
constrained decision-estimation coefficient of the class of Gaussian bandits with unit variance and
means in $[0, 1]$ is at least $\varepsilon \sqrt{K/2}$. -/
example {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (hεK : ε * √(2 * K) ≤ 1 / 2) :
    ε * √(K / 2) ≤ constrainedDec ε (gaussianBanditClass K) :=
  mul_sqrt_le_constrainedDec_gaussianBanditClass hK hε hεK

/-- For $K$ arms, the Gaussian bandit with unit variance and all means $1/2$ has mean reward $1/2$
on every arm, and it lies in the class of Gaussian bandits with means in $[0, 1]$. -/
example {K : ℕ} (a : Fin K) : (gaussianBandit (K := K) fun _ => 1 / 2).meanReward a = 1 / 2 ∧
    (gaussianBandit (K := K) fun _ => 1 / 2) ∈ gaussianBanditClass K :=
  ⟨meanReward_gaussianBandit _ a, ⟨fun _ => 1 / 2, fun _ => ⟨by norm_num, by norm_num⟩, rfl⟩⟩

end CSLibExtTest.ConstrainedDecisionEstimation
