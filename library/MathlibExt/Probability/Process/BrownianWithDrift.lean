/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.HasLaw

/-! # Brownian motion with drift and a diffusion matrix -/

open MeasureTheory
open scoped NNReal Matrix

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- In positive dimension `d`, `B` is a.e. measurable at each time and has almost surely
continuous paths and independent, stationary increments. An increment of length `h` has
multivariate normal law with mean `h • μ` and covariance `h • (σ * σᵀ)`. No restriction is
placed on the initial law or on the rank of the diffusion matrix `σ`.

Source: P. Mörters and Y. Peres, *Brownian Motion*, Cambridge Series in Statistical and
Probabilistic Mathematics 30, Cambridge University Press (2010), Motivation, pp. 1–2:
properties (1)–(4) of a process with values in $\mathbb R^d$ and the names given after them. -/
@[expose] public def IsBrownianWithDrift (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  0 < d ∧ (∀ t, AEMeasurable (B t) P) ∧ HasIndepIncrements B P ∧
    (∀ s t h, P.map (B (s + h) - B s) = P.map (B (t + h) - B t)) ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) ∧
    ∀ t h, HasLaw (B (t + h) - B t)
      (multivariateGaussian ((h : ℝ) • μ) ((h : ℝ) • (σ * σᵀ))) P

/-- In positive dimension, Brownian motion with drift `μ` and diffusion `σ` is equivalent to
having a.e. measurable values, almost surely continuous paths, independent increments and,
for `s ≤ t`, Gaussian increments of mean `(t - s) • μ` and covariance `(t - s) • (σ * σᵀ)`.
Stationarity need not be checked separately. -/
public theorem isBrownianWithDrift_iff [NeZero d] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {μ : EuclideanSpace ℝ (Fin d)} {σ : Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} :
    IsBrownianWithDrift B μ σ P ↔ (∀ t, AEMeasurable (B t) P) ∧ HasIndepIncrements B P ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) ∧
      ∀ s t : ℝ≥0, s ≤ t → HasLaw (B t - B s)
        (multivariateGaussian (((t - s : ℝ≥0) : ℝ) • μ) (((t - s : ℝ≥0) : ℝ) • (σ * σᵀ))) P := by
  rw [IsBrownianWithDrift, and_iff_right (NeZero.pos d)]
  constructor
  · rintro ⟨hm, hi, -, hc, hl⟩
    exact ⟨hm, hi, hc, fun s t hst ↦ by simpa only [add_tsub_cancel_of_le hst] using hl s (t - s)⟩
  · rintro ⟨hm, hi, hc, hl⟩
    have law (t h : ℝ≥0) : HasLaw (B (t + h) - B t)
        (multivariateGaussian ((h : ℝ) • μ) ((h : ℝ) • (σ * σᵀ))) P := by
      simpa only [add_tsub_cancel_left] using hl t (t + h) le_self_add
    exact ⟨hm, hi, fun s t h ↦ (law s h).map_eq.trans (law t h).map_eq.symm, hc, law⟩

end ProbabilityTheory
