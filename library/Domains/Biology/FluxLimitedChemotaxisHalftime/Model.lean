/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.ShearFlowChemotacticSearch
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# The flux-limited chemotaxis model

The two densities have spatially twice continuously differentiable slices and
time derivatives within the nonnegative half-line. The chemical is specified
through its gradient, and the two initial data predicates use nonnegative
mass integrals.
-/

@[expose] public section

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

/-- Chemotactic velocity `(∇c / |∇c|) Ψ(|∇c|)`, set to `0` where `∇c = 0`: the value of the
continuous extension there for a limiter continuous at `0` with `Ψ(0) = 0`.
Sources: An, Kiselev and Yao, *Reaction enhancement by flux-limited chemotaxis*,
arXiv:2508.13704, §1.2. -/
noncomputable def chemotaxisVelocity (Ψ : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ShearFlowSearch.chemotaxisVelocity Ψ g

/-- Divergence of a planar vector field as the trace of its Fréchet derivative, with value `0`
at points where the field is not differentiable. -/
noncomputable def divergence2 (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ((fderiv ℝ F x) (EuclideanSpace.single i 1)) i

/-- Flux limiter `Ψ : R+ → R+`: smooth and non-decreasing on `[0, ∞)`, vanishing at `0`,
linear `Ψ(z) = χz` on `[0, β - δ]` for some buffer `0 < δ < β`, bounded below by `χz` on the
buffer interval `(β - δ, β)`, and saturated `Ψ(z) = v0` on `[β, ∞)`, with `χβ = v0`. An, Kiselev
and Yao take `Ψ` smooth across the buffer with `δ ≪ β` ((1.4)).

Consequently `Ψ(z) ≥ min(χz, v0)` for `z ≥ 0`, by the linear, buffer and saturated ranges. -/
def IsFluxLimiter (Ψ : ℝ → ℝ) (χ v0 β : ℝ) : Prop :=
  ContDiffOn ℝ ∞ Ψ (Ici 0) ∧
  MonotoneOn Ψ (Ici 0) ∧
  Ψ 0 = 0 ∧
  (∀ z, 0 ≤ z → 0 ≤ Ψ z) ∧
  (∃ δ, 0 < δ ∧ δ < β ∧
    (∀ z, 0 ≤ z → z ≤ β - δ → Ψ z = χ * z) ∧
    (∀ z, β - δ < z → z < β → χ * z ≤ Ψ z)) ∧
  (∀ z, β ≤ z → Ψ z = v0) ∧
  χ * β = v0

/-- Classical solution of the rescaled flux-limited chemotaxis system on `R^2` for `t ≥ 0`:
nonnegative densities, `C^2` spatial regularity, time differentiability within `[0, ∞)`, the
pointwise equations `∂t ρ1 - Δρ1 + ∇·(ρ1 V) = -ε ρ1 ρ2` and `∂t ρ2 = -ε ρ1 ρ2` (with `V` the
velocity `(∇c / |∇c|) Ψ(|∇c|)`, set to `0` where `∇c = 0`, and the one-sided time derivative at
`t = 0`), and the
chemical pinned to the Newtonian potential `c = σ⁻¹(-Δ)⁻¹ρ2` through its gradient
`∇c = (2πσ)⁻¹ ∫ (ρ2 t y / ‖x - y‖²) (y - x) dy`, which fixes `c` up to an irrelevant
spatially constant term. Spatial continuity gives measurability, so the mass integrals are
meaningful. -/
def IsChemotaxisSolution (ε σ : ℝ) (Ψ : ℝ → ℝ)
    (ρ1 ρ2 c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ t, 0 ≤ t → ∀ x, 0 ≤ ρ1 t x) ∧
  (∀ t, 0 ≤ t → ∀ x, 0 ≤ ρ2 t x) ∧
  (∀ t, 0 ≤ t → ContDiff ℝ 2 (ρ1 t)) ∧
  (∀ t, 0 ≤ t → ContDiff ℝ 2 (ρ2 t)) ∧
  (∀ t, 0 ≤ t → ContDiff ℝ 2 (c t)) ∧
  (∀ t, 0 ≤ t → ∀ x, DifferentiableWithinAt ℝ (fun s => ρ1 s x) (Ici 0) t) ∧
  (∀ t, 0 ≤ t → ∀ x, DifferentiableWithinAt ℝ (fun s => ρ2 s x) (Ici 0) t) ∧
  (∀ t, 0 ≤ t → ∀ x,
    derivWithin (fun s => ρ1 s x) (Ici 0) t - Laplacian.laplacian (ρ1 t) x +
    divergence2 (fun y => (ρ1 t y) • chemotaxisVelocity Ψ (gradient (c t) y)) x
    = -ε * ρ1 t x * ρ2 t x) ∧
  (∀ t, 0 ≤ t → ∀ x, derivWithin (fun s => ρ2 s x) (Ici 0) t = -ε * ρ1 t x * ρ2 t x) ∧
  (∀ t, 0 ≤ t → ∀ x, gradient (c t) x
    = (1 / (2 * Real.pi * σ)) • ∫ y, (ρ2 t y / ‖x - y‖ ^ 2) • (y - x))

/-- Initial condition for `ρ2`: `2θ 1_{B(0,1-δ0)} ≤ ρ2(·,0) ≤ 2θ 1_{B(0,1)}` pointwise with
`0 < δ0 < 1`, and `7πθ/4 ≤ ‖ρ2(·,0)‖1 ≤ 2πθ`. An, Kiselev and Yao assume `δ0` sufficiently
small to ensure the lower mass bound ((1.5)); here the mass bound itself is assumed. The masses
are integrals of nonnegative functions, with values in `[0, ∞]`. -/
def IsInitialRho2 (ρ2 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (θ δ0 : ℝ) : Prop :=
  0 < δ0 ∧ δ0 < 1 ∧
  (∀ x, Set.indicator (Metric.ball 0 (1 - δ0)) (fun _ => 2 * θ) x ≤ ρ2 0 x ∧
    ρ2 0 x ≤ Set.indicator (Metric.ball 0 1) (fun _ => 2 * θ) x) ∧
  ENNReal.ofReal (7 * Real.pi * θ / 4) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 0 x) ∧
  ∫⁻ x, ENNReal.ofReal (ρ2 0 x) ≤ ENNReal.ofReal (2 * Real.pi * θ)

/-- Initial condition for `ρ1`: mass `M0` in `{|x| ≤ L}` and at most a fraction `κ` of it in
`{|x| ≤ L/2}`. An, Kiselev and Yao state `∫_{|x|≤L/2} ρ1(·,0) ≪ M0` (negligible) ((1.5)); the
fraction `κ > 0` is one of the universal thresholds of the half-time theorem. No radial symmetry
is assumed. -/
def IsInitialRho1 (ρ1 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (M0 L κ : ℝ) : Prop :=
  (∫⁻ x in Metric.closedBall 0 L, ENNReal.ofReal (ρ1 0 x) = ENNReal.ofReal M0) ∧
  (∫⁻ x in Metric.closedBall 0 (L / 2), ENNReal.ofReal (ρ1 0 x) ≤ ENNReal.ofReal (κ * M0))

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
