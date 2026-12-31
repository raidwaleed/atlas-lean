/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Dimension.Basic
public import WantedExt.Biology.Epidemiology.HeterogeneousNextGenerationOperatorWanted

/-!
# The basic reproduction number for separable infectivity

Individuals carry a heterogeneity state (h-state) in a measure space `Ω` with a σ-finite
measure `μ`.
`S ω` is the disease-free susceptible density and `A τ ζ ω` the expected infectivity, towards a
susceptible in h-state `ζ`, of an individual infected `τ` time units ago in h-state `ω`. The
next-generation operator sends the h-state density `φ` of one generation of infected individuals
to the density `ζ ↦ S ζ ∫_Ω (∫_0^∞ A τ ζ ω dτ) φ ω dω` of the cases they cause, and the basic
reproduction number `R₀` is its spectral radius. When the expected total infectivity
`∫_0^∞ A τ ζ ω dτ` factorizes as `a ζ * b ω`, with `b` almost everywhere measurable and `a S`
and `b` each nonzero on a set of positive measure, the operator has rank one and
`R₀ = ∫_Ω a b S`.

## Main statement

* `rank_eq_one_and_generationGrowth_eq_integral`.

## Implementation notes

The statement reuses main's notions: the total infectivity
`HeterogeneousNextGenerationOperatorWanted.integratedInfectivity`, the next-generation operator
on `L¹(Ω, μ)` as any bounded operator `K` with
`HeterogeneousNextGenerationOperatorWanted.RepresentsNextGenerationOperator S A K` (which
determines it), and `R₀` as `NextGenerationOperatorWanted.generationGrowth K`, the Gelfand radius
of `K`, equal to the spectral radius of its complexification.

The value part under stronger hypotheses (`a`, `b`, `S` measurable, `b` essentially bounded,
`S a` integrable, and `K` given directly by `K φ = S a ∫ b φ`) is main's
`NextGenerationOperatorWanted.generationGrowth_eq_integral_of_separable`.

## References

* A. Widder, C. Kuehn, *Heterogeneous population dynamics and scaling laws near epidemic
  outbreaks*, arXiv:1411.7323 (2014), Section 4, Proposition 1; Math. Biosci. Eng. 13(5)
  (2016), 1093–1118. The source quotes the result from O. Diekmann, J. A. P. Heesterbeek and
  J. A. J. Metz, J. Math. Biol. 28 (1990), 365–382.
-/

@[expose] public section

open MeasureTheory
open WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted
open WantedExt.Biology.Epidemiology.HeterogeneousNextGenerationOperatorWanted

namespace WantedExt.Biology.SeparableInfectivityReproductionNumberWanted

/-- **Reproduction number for separable infectivity** (Widder and Kuehn 2014, Section 4,
Proposition 1, after Diekmann, Heesterbeek and Metz). Let `μ` be a σ-finite measure on the
h-state space `Ω`, `S ≥ 0` the disease-free susceptible density, and `a, b ≥ 0` functions on `Ω`,
`b` almost everywhere measurable, such that the expected total infectivity factorizes,
`integratedInfectivity A ζ ω = ∫_0^∞ A τ ζ ω dτ = a ζ * b ω` for all `ζ, ω`, with `a S` and `b`
each nonzero on a set of positive measure. Let `K` be the next-generation operator on
`L¹(Ω, μ)`, a bounded operator with `RepresentsNextGenerationOperator S A K`, that is,
`(K φ)(ζ) = S ζ ∫_Ω (∫_0^∞ A τ ζ ω dτ) φ ω dω` for almost every `ζ`. Then `K` has rank one (its
range has dimension `1`) and the basic reproduction number `R₀ = generationGrowth K` is
`∫_Ω a ω b ω S ω dω`.

Main's `generationGrowth_eq_integral_of_separable` gives the value of `R₀` when `a`, `b`, `S` are
measurable, `b` is essentially bounded and `S a` is integrable; this statement adds the rank and
assumes only what the page needs.

Neither σ-finiteness nor the measurability of `b` can be dropped. For `μ = ∞ • δ` on a point,
`L¹(Ω, μ) = 0`, so `K = 0` has rank zero. For `b` the indicator of a non-measurable subset of
`[0, 1]` of full outer measure whose complement also has full outer measure, no `b φ` with
`φ ≠ 0` in `L¹` is measurable, so every integral in the formula is `0` and `K = 0`. -/
theorem_wanted rank_eq_one_and_generationGrowth_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SigmaFinite μ] {S a b : Ω → ℝ} {A : ℝ → Ω → Ω → ℝ}
    (hb_meas : AEMeasurable b μ)
    (hS : ∀ ω, 0 ≤ S ω) (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω)
    (hA : ∀ ζ ω, integratedInfectivity A ζ ω = a ζ * b ω)
    (haS_pos : 0 < μ {ω | a ω * S ω ≠ 0}) (hb_pos : 0 < μ {ω | b ω ≠ 0})
    (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (hK : RepresentsNextGenerationOperator S A K) :
    Module.rank ℝ (LinearMap.range (K : Lp ℝ 1 μ →ₗ[ℝ] Lp ℝ 1 μ)) = 1 ∧
      generationGrowth K = ∫ ω, a ω * b ω * S ω ∂μ

end WantedExt.Biology.SeparableInfectivityReproductionNumberWanted
