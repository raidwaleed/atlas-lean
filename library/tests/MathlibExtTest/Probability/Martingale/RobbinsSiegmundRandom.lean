/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Martingale.RobbinsSiegmundRandom

/-!
# Tests for the Robbins–Siegmund theorem with random coefficients

* A nonnegative adapted process whose conditional expectations, in $[0, \infty]$, do not increase
  converges almost surely; no integrability is assumed. The example assumes a probability space
  with a filtration.
* With a random factor: if $\mathbb E[V_{n+1} \mid \mathcal F_n] \le (1 + \beta_n) V_n$ with
  $\sum_n \beta_n < \infty$ almost surely, then $V_n$ converges almost surely. The example assumes
  nonnegative adapted $V$ and $\beta$.
-/

namespace MathlibExtTest.Probability.Martingale.RobbinsSiegmundRandom

open MeasureTheory Filter Topology

/-- A nonnegative process whose conditional expectations do not increase converges. -/
example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {V : ℕ → Ω → ℝ} (hV : ∀ n, Measurable[ℱ n] (V n))
    (hV0 : ∀ n ω, 0 ≤ V n ω)
    (h : ∀ n, ∀ᵐ ω ∂μ, μ⁻[fun ω ↦ ENNReal.ofReal (V (n + 1) ω) | ℱ n] ω ≤
      ENNReal.ofReal (V n ω)) :
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun n ↦ V n ω) atTop (𝓝 L) := by
  have := ae_exists_tendsto_and_summable_of_condLExp_le (μ := μ) (ℱ := ℱ) (β := fun _ _ ↦ 0)
    (ξ := fun _ _ ↦ 0) (ζ := fun _ _ ↦ 0) hV (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) hV0 (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun n ↦ (h n).mono fun ω hω ↦ by simpa using hω)
    (Eventually.of_forall fun _ ↦ summable_zero) (Eventually.of_forall fun _ ↦ summable_zero)
  exact this.mono fun ω hω ↦ hω.1

/-- With a random factor whose sum is finite, the process converges. -/
example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {V β : ℕ → Ω → ℝ} (hV : ∀ n, Measurable[ℱ n] (V n))
    (hβ : ∀ n, Measurable[ℱ n] (β n)) (hV0 : ∀ n ω, 0 ≤ V n ω) (hβ0 : ∀ n ω, 0 ≤ β n ω)
    (h : ∀ n, ∀ᵐ ω ∂μ, μ⁻[fun ω ↦ ENNReal.ofReal (V (n + 1) ω) | ℱ n] ω ≤
      ENNReal.ofReal ((1 + β n ω) * V n ω))
    (hβs : ∀ᵐ ω ∂μ, Summable fun n ↦ β n ω) :
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun n ↦ V n ω) atTop (𝓝 L) := by
  have := ae_exists_tendsto_and_summable_of_condLExp_le (μ := μ) (ℱ := ℱ) (β := β)
    (ξ := fun _ _ ↦ 0) (ζ := fun _ _ ↦ 0) hV hβ (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) hV0 hβ0 (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun n ↦ (h n).mono fun ω hω ↦ by simpa using hω) hβs
    (Eventually.of_forall fun _ ↦ summable_zero)
  exact this.mono fun ω hω ↦ hω.1

end MathlibExtTest.Probability.Martingale.RobbinsSiegmundRandom
