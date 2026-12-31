/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.NoisyLIFLyapunov
import Mathlib.Tactic.NormNum

/-!
# Tests for the Lyapunov exponent of the noisy LIF difference

With $a_1 = -1$, $a_2 = 1/2$ and $b_2 = 1$, the condition $a_2 \le |a_1| b_2 \le a_2 + b_2$
holds, and the exponent is $-1 - 1/2 = -3/2$, between the bounds $-25/8$ and $-1/8$. At time
zero the closed form starts at $\epsilon_0$ when the driving paths start at zero.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open Domains.Biology.Neuroscience.NoisyLIFLyapunov

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P) :
    ∀ᵐ ω ∂P, ∀ ε₀ : EuclideanSpace ℝ (Fin d), ε₀ ≠ 0 →
      Tendsto (fun t : ℝ≥0 ↦ Real.log ‖lifDifference (-1) 1 W ε₀ t ω‖ / t) atTop
        (𝓝 (-3 / 2)) := by
  have h := lyapunov_bounds_lifDifference (P := P) (a₁ := -1) (a₂ := 1 / 2) (b₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW
  filter_upwards [h] with ω hω ε₀ hε₀
  convert (hω ε₀ hε₀).1 using 2
  norm_num

example {Ω : Type*} {d : ℕ} (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) (hW0 : ∀ i, W i 0 ω = 0)
    (ε₀ : EuclideanSpace ℝ (Fin d)) (a₁ b₂ : ℝ) :
    lifDifference a₁ b₂ W ε₀ 0 ω = ε₀ := by
  ext i
  simp [lifDifference, hW0]
