/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Model
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# From boundary repulsion to an interior stationary law

These are ordinary invariant laws, without conditioning on survival. The joint
transition law is tied to the ecological coefficients by their martingale problem.
-/

@[expose] public section

namespace PopulationDynamics.Invasion

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Matrix

namespace EcologicalCoefficients

/-- **Two competitors in two switching environments.** In each mode `k` suppose species `i` has
per-capita drift `ℓᵢ(k) − ∑ⱼ aᵢⱼ(k)xⱼ` with all competition coefficients strictly positive,
no diffusion, and constant positive switching rates `r` (zero to one) and `s` (one to zero).
The joint laws realize this PDMP. Assume each species' intrinsic growth averaged under the
environmental weights `(s/(r+s), r/(r+s))` is positive. For each species take an invariant
probability carried by its positive single-species axis. If both missing species have positive
invasion rates at the opposite axis laws, then both persist in probability and there is a unique
invariant probability carried by the interior, approached weakly from every interior start.
No total-variation assertion is made here without the extra irreducibility of Theorem 3.1.

Sources: Hening and Li, *Stationary distributions of persistent ecological systems*,
arXiv:2003.04398v2, (3.3), (6.4) and Theorem 6.1. -/
theorem_wanted switching_competitors_coexist
    (ℓ : Fin 2 → Fin 2 → ℝ) (a : Fin 2 → Fin 2 → Fin 2 → ℝ) (ha : ∀ i j k, 0 < a i j k)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (d : EcologicalCoefficients 2 2)
    (hf : ∀ i z, d.f i z = ℓ i z.2 - ∑ j, a i j z.2 * (z.1 j : ℝ))
    (hg : ∀ i z, d.g i z = 0)
    (hq : ∀ x, d.q x 0 0 = -r ∧ d.q x 0 1 = r ∧ d.q x 1 0 = s ∧ d.q x 1 1 = -s)
    {Ω : Type*} [MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (P : State 2 2 → Measure Ω) (Z : ℝ≥0 → Ω → State 2 2)
    (K : ℝ≥0 → Kernel (State 2 2) (State 2 2)) (hmodel : d.Realizes ℱ P Z K)
    (hsolo : ∀ i, 0 < s / (r + s) * ℓ i 0 + r / (r + s) * ℓ i 1)
    (μ : Fin 2 → Measure (State 2 2)) (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hinv : ∀ i t, (K t).Invariant (μ i))
    (haxis : ∀ i, (μ i) {z | 0 < z.1 i ∧ ∀ j, j ≠ i → z.1 j = 0} = 1)
    (hmutual : 0 < invasionRate d.f (μ 1) 0 ∧ 0 < invasionRate d.f (μ 0) 1) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : State 2 2, (∀ i, 0 < x.1 i) →
      1 - ε ≤ liminf (fun t : ℝ≥0 => (K t x).real {z | ∀ i, δ ≤ (z.1 i : ℝ)}) atTop) ∧
    ∃ π : Measure (State 2 2), IsProbabilityMeasure π ∧ π {z | ∀ i, 0 < z.1 i} = 1 ∧
      (∀ t, (K t).Invariant π) ∧
      (∀ ν : Measure (State 2 2), IsProbabilityMeasure ν → ν {z | ∀ i, 0 < z.1 i} = 1 →
        (∀ t, (K t).Invariant ν) → ν = π) ∧
      ∀ x : State 2 2, (∀ i, 0 < x.1 i) → ∀ φ : BoundedContinuousFunction (State 2 2) ℝ,
        Tendsto (fun t => ∫ z, φ z ∂K t x) atTop (𝓝 (∫ z, φ z ∂π))

end EcologicalCoefficients

end PopulationDynamics.Invasion
