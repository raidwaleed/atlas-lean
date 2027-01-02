/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.StochasticApproximation.RobbinsMonro

/-!
# Tests for Robbins–Monro stochastic approximation

* For the regression function $M(y) = y$ at the level $0$, the iterates converge to $0$ almost
  surely. The example assumes steps with a divergent sum and a finite sum of squares, a square
  integrable start and centred noise with conditional second moment at most $\sigma^2$.
* Without noise and from $x_1 = 2$, the iterates of the counterexample tend to $1$. The example
  assumes the recursion of the counterexample.
-/

namespace CSLibExtTest.MachineLearning.StochasticApproximation.RobbinsMonro

open MeasureTheory Filter Topology
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.RobbinsMonro

/-- For the regression function $M(y) = y$ at the level $0$, the iterates converge to $0$. -/
example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {σ : ℝ} {a : ℕ → ℝ} {x Y : ℕ → Ω → ℝ}
    (ha : ∀ n, 0 < a n) (ha_div : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop atTop)
    (ha_sq : Summable fun n ↦ a n ^ 2) (hx0m : Measurable[ℱ 0] (x 0)) (hx0 : MemLp (x 0) 2 μ)
    (hYm : ∀ n, Measurable[ℱ (n + 1)] (Y n)) (hx : ∀ n ω, x (n + 1) ω = x n ω - a n * Y n ω)
    (hY : ∀ n, IsCenteredNoise (ℱ n) μ (fun ω ↦ Y n ω - x n ω) fun _ ↦ σ ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ x n ω) atTop (𝓝 0) :=
  (ae_tendsto_of_continuous (M := id) (α := 0) (θ := 0) (C := 1) continuous_id
    (fun y hy ↦ by simpa using mul_self_pos.2 hy) (fun y ↦ by simp) ha ha_div ha_sq hx0m hx0
    hYm (fun n ω ↦ by simpa using hx n ω) (fun n ↦ by simpa using hY n)).1

/-- Without noise and from $x_1 = 2$, the iterates of the counterexample tend to $1$. -/
example (x : ℕ → ℝ) (hx1 : x 1 = 2)
    (hx : ∀ n, 1 ≤ n → x (n + 1) = x n - 1 / ((n : ℝ) + 1) *
      (if x n ≤ 1 then x n else x n - 1)) :
    Tendsto x atTop (𝓝 1) :=
  (vanishing_drift_counterexample.2.2.2 x (by rw [hx1]; norm_num) hx).1

end CSLibExtTest.MachineLearning.StochasticApproximation.RobbinsMonro
