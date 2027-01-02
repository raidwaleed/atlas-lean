/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity

/-!
# Free energy of solute diffusion and osmotic membrane flow

Two smooth extensions represent the intracellular (`0`) and extracellular (`1`) traces.
Spatial derivatives are derivatives of these extensions; no continuity of concentrations
or pressure across the membrane is imposed.

## Main results

* `WantedExt.Biology.MembraneFreeEnergyWanted.membrane_free_energy_identity`: the free-energy
  identity `d(G_S + E_elas)/dt = -I_p - J_p - J_a`, the signs of the two passive dissipations, and
  the decay of the energy when the pumps are off.

## Proof

* Divergence theorem. A field tangent to the zero set of a regular function has no flux through
  it: test against smooth functions of the level that increase to the indicator of the sublevel
  set. Near a point of the zero set, integration along the normal of that point expresses the flux
  as an integral over a tangent plane, and the orthogonal projection of the zero set to that plane
  is almost isometric, so this integral differs from the one for the area measure by a small
  relative error. A partition of unity sums the errors, which then tend to zero.
* Transport. The material motion pulls the integral over a moving fluid region back to a fixed
  region, where it is differentiated under the integral sign.
* Interior. By the advection–diffusion, Stokes and incompressibility equations, the transported
  entropy plus the bulk dissipation is the divergence of one energy flux on each side.
* Boundary. The energy flux is tangent to the outer wall. On the membrane the velocities of both
  sides agree and are divergence free, so the normal components of their directional derivatives
  agree. Hence the transposed velocity gradient drops out of the jump, which is the elastic power
  minus the passive dissipation and the pump power.
-/

set_option linter.style.longFile 2500

@[expose] public section

namespace WantedExt.Biology.MembraneFreeEnergyWanted

open MeasureTheory Set
open scoped BigOperators

/-- Three-dimensional Euclidean physical space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Intracellular trace minus extracellular trace, using the same outward normal. -/
def jump {V : Type*} [Sub V] (f : Fin 2 → V) : V := f 0 - f 1

/-- Divergence in the standard orthonormal coordinates of physical space. -/
noncomputable def spatialDivergence (v : Space → Space) (x : Space) : ℝ :=
  ∑ j : Fin 3, (fderiv ℝ v x (EuclideanSpace.single j 1)) j

/-- Squared Frobenius norm of a velocity gradient, as the sum of squared column norms. -/
noncomputable def velocityGradientSq (v : Space → Space) (x : Space) : ℝ :=
  ∑ j : Fin 3, ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ 2

/-- Level sets and a material parametrization of the moving membrane. -/
structure Geometry where
  outerLevel : Space → ℝ
  membraneLevel : ℝ → Space → ℝ
  position : ℝ → Space ≃ₜ Space
  referenceTime : ℝ

/-- The fixed outer domain: the points where the outer level function is negative,
`{x | g.outerLevel x < 0}`. -/
def Geometry.domain (g : Geometry) : Set Space := {x | g.outerLevel x < 0}

/-- The two fluid regions at time `t`, inside the outer domain: the intracellular region (index
`0`), `g.domain ∩ {x | g.membraneLevel t x < 0}`, and the extracellular region (index `1`),
`g.domain ∩ {x | 0 < g.membraneLevel t x}`. -/
def Geometry.region (g : Geometry) (s : Fin 2) (t : ℝ) : Set Space :=
  g.domain ∩ {x | if s = 0 then g.membraneLevel t x < 0 else 0 < g.membraneLevel t x}

/-- The membrane is the zero level set. -/
def Geometry.membrane (g : Geometry) (t : ℝ) : Set Space :=
  {x | g.membraneLevel t x = 0}

/-- The normal points from the negative intracellular level set to the extracellular region. -/
noncomputable def Geometry.normal (g : Geometry) (t : ℝ) (x : Space) : Space :=
  ‖gradient (g.membraneLevel t) x‖⁻¹ • gradient (g.membraneLevel t) x

/-- Outward normal to the fixed domain. -/
noncomputable def Geometry.outerNormal (g : Geometry) (x : Space) : Space :=
  ‖gradient g.outerLevel x‖⁻¹ • gradient g.outerLevel x

/-- Material membrane velocity at its current spatial position. -/
noncomputable def Geometry.membraneVelocity (g : Geometry) (t : ℝ) (x : Space) : Space :=
  deriv (fun r => g.position r ((g.position t).symm x)) t

/-- Surface area, normalized to agree with Euclidean two-dimensional Lebesgue measure. -/
noncomputable def Geometry.surfaceMeasure (g : Geometry) (t : ℝ) : Measure Space :=
  (Measure.euclideanHausdorffMeasure 2).restrict (g.membrane t)

/-- A membrane configuration maps reference membrane points to their current positions. -/
def Geometry.configuration (g : Geometry) (t : ℝ) :
    {x // x ∈ g.membrane g.referenceTime} → Space :=
  fun x => g.position t x.val

/-- Fields for finitely many uncharged solutes and an elastic membrane energy functional. -/
structure Model (g : Geometry) (N : ℕ) where
  entropy : (Fin N → ℝ) → ℝ
  concentrationDomain : Set (Fin N → ℝ)
  concentration : Fin 2 → ℝ → Space → Fin N → ℝ
  velocity : Fin 2 → ℝ → Space → Space
  pressure : Fin 2 → ℝ → Space → ℝ
  diffusion : Fin 2 → Fin N → ℝ
  viscosity : ℝ
  thermalEnergy : ℝ
  passiveSoluteFlux : ℝ → Space → Fin N → ℝ
  activeSoluteFlux : ℝ → Space → Fin N → ℝ
  waterFlux : ℝ → Space → ℝ
  elasticForce : ℝ → Space → Space
  elasticEnergy : ({x // x ∈ g.membrane g.referenceTime} → Space) → ℝ

/-- Chemical potential is the partial derivative of the general entropy density. -/
noncomputable def Model.chemicalPotential {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) (k : Fin N) : ℝ :=
  fderiv ℝ m.entropy (m.concentration s t x) (Pi.single k 1)

/-- The entropic water potential `σ(c) - ∑ₖ cₖ μₖ`, where `σ = m.entropy` is the entropy density,
`c = m.concentration s t x` the side-`s` concentrations at `(t, x)` and
`μₖ = m.chemicalPotential s t x k` the chemical potentials. -/
noncomputable def Model.entropicWaterPotential {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) : ℝ :=
  m.entropy (m.concentration s t x) -
    ∑ k, m.concentration s t x k * m.chemicalPotential s t x k

/-- The Newtonian stress `η (∇u + (∇u)ᵀ) - p I` on side `s` at `(t, x)`, with `η = m.viscosity`,
`u = m.velocity s t` and `p = m.pressure s t x`; `(∇u)ᵀ` is the Euclidean adjoint of the velocity
gradient. -/
noncomputable def Model.stress {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) : Space →L[ℝ] Space :=
  m.viscosity • (fderiv ℝ (m.velocity s t) x + (fderiv ℝ (m.velocity s t) x).adjoint) -
    m.pressure s t x • ContinuousLinearMap.id ℝ Space

/-- The water potential on side `s` at `(t, x)`: the entropic water potential minus the normal
stress, `m.entropicWaterPotential s t x - n · (Σ n)`, with `n = g.normal t x` and
`Σ = m.stress s t x`. -/
noncomputable def Model.waterPotential {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) : ℝ :=
  m.entropicWaterPotential s t x -
    inner ℝ (g.normal t x) (m.stress s t x (g.normal t x))

/-- The total flux of solute `k` on side `s` at `(t, x)` in the stationary frame:
`cₖ u - (cₖ Dₖ / (k_B T)) ∇μₖ`, with `cₖ = m.concentration s t x k`, `u = m.velocity s t x`,
`Dₖ = m.diffusion s k`, `k_B T = m.thermalEnergy` and `μₖ = m.chemicalPotential s t · k`. -/
noncomputable def Model.soluteFlux {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) (k : Fin N) : Space :=
  m.concentration s t x k • m.velocity s t x -
    (m.concentration s t x k * m.diffusion s k / m.thermalEnergy) •
      gradient (fun y => m.chemicalPotential s t y k) x

/-- The bulk dissipation density on side `s` at `(t, x)`: `η ‖∇u‖² + ∑ₖ (cₖ Dₖ / (k_B T)) ‖∇μₖ‖²`,
where `‖∇u‖²` is the squared Frobenius norm of the velocity gradient (`velocityGradientSq`),
`η = m.viscosity`, and `cₖ`, `Dₖ`, `k_B T` and `μₖ` are as in the solute flux. -/
noncomputable def Model.bulkDissipationDensity {g : Geometry} {N : ℕ}
    (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space) : ℝ :=
  m.viscosity * velocityGradientSq (m.velocity s t) x +
    ∑ k, (m.concentration s t x k * m.diffusion s k / m.thermalEnergy) *
      ‖gradient (fun y => m.chemicalPotential s t y k) x‖ ^ 2

/-- The passive membrane dissipation density at `(t, x)`: `[ψ] j_w + ∑ₖ [μₖ] jₖ`, where `[·]` is the
jump (intracellular minus extracellular) of the water potential `ψ` and of the chemical potentials
`μₖ`, `j_w = m.waterFlux t x` and `jₖ = m.passiveSoluteFlux t x k`. -/
noncomputable def Model.passiveDissipationDensity {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) (x : Space) : ℝ :=
  jump (fun s => m.waterPotential s t x) * m.waterFlux t x +
    ∑ k, jump (fun s => m.chemicalPotential s t x k) * m.passiveSoluteFlux t x k

/-- The active power density at `(t, x)`: `∑ₖ [μₖ] aₖ`, the jumps (intracellular minus
extracellular) of the chemical potentials times the active solute fluxes
`aₖ = m.activeSoluteFlux t x k`; no sign is imposed on it. -/
noncomputable def Model.activePowerDensity {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) (x : Space) : ℝ :=
  ∑ k, jump (fun s => m.chemicalPotential s t x k) * m.activeSoluteFlux t x k

/-- The solute free energy at time `t`: `∑ₛ ∫_{g.region s t} σ(cₛ(t, x)) dx`, the entropy density
`σ = m.entropy` of the side-`s` concentrations integrated separately over the two fluid regions. -/
noncomputable def Model.soluteFreeEnergy {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) : ℝ :=
  ∑ s : Fin 2, ∫ x in g.region s t, m.entropy (m.concentration s t x)

/-- Total free energy of the solutes and the current elastic configuration. -/
noncomputable def Model.totalFreeEnergy {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) : ℝ :=
  m.soluteFreeEnergy t + m.elasticEnergy (g.configuration t)

/-- The bulk passive dissipation `I_p` at time `t`:
`∑ₛ ∫_{g.region s t} m.bulkDissipationDensity s t x dx`, the bulk dissipation density integrated
over the two fluid regions. -/
noncomputable def Model.bulkDissipation {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) : ℝ :=
  ∑ s : Fin 2, ∫ x in g.region s t, m.bulkDissipationDensity s t x

/-- The membrane passive dissipation `J_p` at time `t`: the passive dissipation density
`m.passiveDissipationDensity t` integrated over the membrane against the surface measure
`g.surfaceMeasure t`. -/
noncomputable def Model.passiveDissipation {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) : ℝ :=
  ∫ x, m.passiveDissipationDensity t x ∂g.surfaceMeasure t

/-- The signed membrane pump power `J_a` at time `t`: the active power density
`m.activePowerDensity t` integrated over the membrane against the surface measure
`g.surfaceMeasure t`. -/
noncomputable def Model.activePower {g : Geometry} {N : ℕ}
    (m : Model g N) (t : ℝ) : ℝ :=
  ∫ x, m.activePowerDensity t x ∂g.surfaceMeasure t

/-- Smooth bounded geometry on a closed time interval. Regular level sets specify the
smooth boundaries; the material parametrization transports both regions and their membrane. -/
structure SmoothGeometry (g : Geometry) (a b : ℝ) : Prop where
  referenceTime_mem : g.referenceTime ∈ Icc a b
  domain_nonempty : g.domain.Nonempty
  bounded : IsCompact (closure g.domain)
  outer_smooth : ContDiff ℝ ⊤ g.outerLevel
  outer_regular : ∀ x ∈ frontier g.domain, gradient g.outerLevel x ≠ 0
  level_smooth : ∀ t ∈ Icc a b, ∀ x : Space,
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => g.membraneLevel z.1 z.2) (t, x)
  position_smooth : ∀ t ∈ Icc a b, ∀ x : Space,
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => g.position z.1 z.2) (t, x)
  inverse_smooth : ∀ t ∈ Icc a b, ∀ x : Space,
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => (g.position z.1).symm z.2) (t, x)
  reference_position : g.position g.referenceTime = Homeomorph.refl Space
  transport_regions : ∀ t ∈ Icc a b, ∀ s : Fin 2,
    g.position t '' g.region s g.referenceTime = g.region s t
  transport_membrane : ∀ t ∈ Icc a b,
    g.position t '' g.membrane g.referenceTime = g.membrane t
  membrane_compact : ∀ t ∈ Icc a b, IsCompact (g.membrane t)
  membrane_nonempty : ∀ t ∈ Icc a b, (g.membrane t).Nonempty
  membrane_regular : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    gradient (g.membraneLevel t) x ≠ 0
  interior_containment : ∀ t ∈ Icc a b, closure (g.region 0 t) ⊆ g.domain
  interior_boundary : ∀ t ∈ Icc a b, frontier (g.region 0 t) = g.membrane t
  exterior_boundary : ∀ t ∈ Icc a b,
    frontier (g.region 1 t) = g.membrane t ∪ frontier g.domain
  surface_finite : ∀ t ∈ Icc a b, g.surfaceMeasure t univ < ⊤

/-- Smooth admissible fields, with finite integrals and endpoint continuity. These make
explicit the smooth-solution regularity in the source, including one-sided smooth extensions. -/
structure SmoothFields {g : Geometry} {N : ℕ} (m : Model g N) (a b : ℝ) : Prop where
  concentrationDomain_open : IsOpen m.concentrationDomain
  entropy_smooth : ContDiffOn ℝ ⊤ m.entropy m.concentrationDomain
  thermalEnergy_pos : 0 < m.thermalEnergy
  viscosity_pos : 0 < m.viscosity
  diffusion_nonneg : ∀ s k, 0 ≤ m.diffusion s k
  concentration_admissible : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    m.concentration s t x ∈ m.concentrationDomain ∧ ∀ k, 0 ≤ m.concentration s t x k
  concentration_smooth : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => m.concentration s z.1 z.2) (t, x)
  velocity_smooth : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => m.velocity s z.1 z.2) (t, x)
  pressure_smooth : ∀ s t, t ∈ Icc a b → ∀ x ∈ closure (g.region s t),
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => m.pressure s z.1 z.2) (t, x)
  passiveFlux_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => m.passiveSoluteFlux z.1 z.2) (t, x)
  activeFlux_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => m.activeSoluteFlux z.1 z.2) (t, x)
  waterFlux_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => m.waterFlux z.1 z.2) (t, x)
  elasticForce_smooth : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => m.elasticForce z.1 z.2) (t, x)
  entropy_integrable : ∀ s t, t ∈ Icc a b →
    IntegrableOn (fun x => m.entropy (m.concentration s t x)) (g.region s t)
  bulk_integrable : ∀ s t, t ∈ Icc a b →
    IntegrableOn (m.bulkDissipationDensity s t) (g.region s t)
  passive_integrable : ∀ t ∈ Icc a b,
    Integrable (m.passiveDissipationDensity t) (g.surfaceMeasure t)
  active_integrable : ∀ t ∈ Icc a b,
    Integrable (m.activePowerDensity t) (g.surfaceMeasure t)
  elasticPower_integrable : ∀ t ∈ Icc a b,
    Integrable (fun x => inner ℝ (m.elasticForce t x) (g.membraneVelocity t x))
      (g.surfaceMeasure t)
  energy_continuous : ContinuousOn m.totalFreeEnergy (Icc a b)

/-- For `t` in `(a, b)`: in each fluid region, advection–diffusion
`∂ₜcₖ + ∇·(cₖ u) = ∇·((cₖ Dₖ / (k_B T)) ∇μₖ)`, Stokes flow `η Δu - ∇p = 0` and incompressibility
`∇·u = 0`; on the membrane, on both faces, solute conservation `Jₖ·n = cₖ (w·n) + jₖ + aₖ` and
osmotic slip `u - w = j_w n`, with `w` the membrane velocity and `n` the normal pointing out of the
intracellular region, force balance `[Σ n] = F` and the elastic variation
`d/dt E(configuration) = -∫ F·w dS`; on the outer wall, no extracellular solute flux `Jₖ·ν = 0` and
no slip `u = 0`. For `t` in `[a, b]`, the passivity inequalities `[μₖ] jₖ ≥ 0` and `[ψ] j_w ≥ 0`
hold on the membrane. -/
structure MembraneEquations {g : Geometry} {N : ℕ} (m : Model g N) (a b : ℝ) : Prop where
  advection_diffusion : ∀ t ∈ Ioo a b, ∀ s x, x ∈ g.region s t → ∀ k,
    deriv (fun r => m.concentration s r x k) t +
        spatialDivergence (fun y => m.concentration s t y k • m.velocity s t y) x =
      spatialDivergence (fun y =>
        (m.concentration s t y k * m.diffusion s k / m.thermalEnergy) •
          gradient (fun z => m.chemicalPotential s t z k) y) x
  stokes : ∀ t ∈ Ioo a b, ∀ s x, x ∈ g.region s t →
    m.viscosity • Laplacian.laplacian (m.velocity s t) x -
      gradient (m.pressure s t) x = 0
  incompressible : ∀ t ∈ Ioo a b, ∀ s x, x ∈ g.region s t →
    spatialDivergence (m.velocity s t) x = 0
  solute_conservation : ∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t, ∀ s k,
    inner ℝ (m.soluteFlux s t x k) (g.normal t x) =
      m.concentration s t x k * inner ℝ (g.membraneVelocity t x) (g.normal t x) +
        m.passiveSoluteFlux t x k + m.activeSoluteFlux t x k
  solute_passive : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t, ∀ k,
    0 ≤ jump (fun s => m.chemicalPotential s t x k) * m.passiveSoluteFlux t x k
  force_balance : ∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t,
    jump (fun s => m.stress s t x (g.normal t x)) = m.elasticForce t x
  elastic_variation : ∀ t ∈ Ioo a b,
    HasDerivAt (fun r => m.elasticEnergy (g.configuration r))
      (-(∫ x, inner ℝ (m.elasticForce t x) (g.membraneVelocity t x)
        ∂g.surfaceMeasure t)) t
  osmotic_slip : ∀ t ∈ Ioo a b, ∀ x ∈ g.membrane t, ∀ s,
    m.velocity s t x - g.membraneVelocity t x = m.waterFlux t x • g.normal t x
  water_passive : ∀ t ∈ Icc a b, ∀ x ∈ g.membrane t,
    0 ≤ jump (fun s => m.waterPotential s t x) * m.waterFlux t x
  outer_solute_noFlux : ∀ t ∈ Ioo a b, ∀ x ∈ frontier g.domain, ∀ k,
    inner ℝ (m.soluteFlux 1 t x k) (g.outerNormal x) = 0
  outer_noSlip : ∀ t ∈ Ioo a b, ∀ x ∈ frontier g.domain, m.velocity 1 t x = 0

open Filter Topology
open scoped ContDiff NNReal ENNReal
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted
  (testFunction_partitionOfUnity)

/-! ### Cutoffs and the divergence -/

private theorem exists_cutoff {K U : Set Space} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ θ : Space → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ᶠ x in 𝓝ˢ K, θ x = 1) ∧ ∀ x, θ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU h
  obtain ⟨f, h1, h0, h01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    (modelWithCornersSelf ℝ Space) hK.isClosed hKL
  have hs : tsupport f ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) hL.isClosed
  exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff,
    hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hLU, h1, h01⟩

private theorem sum_smul_single (v : Space) :
    ∑ j, v j • EuclideanSpace.single j (1 : ℝ) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private theorem div_smul {h : Space → ℝ} {F : Space → Space} {x : Space}
    (hh : DifferentiableAt ℝ h x) (hF : DifferentiableAt ℝ F x) :
    spatialDivergence (fun y => h y • F y) x =
      fderiv ℝ h x (F x) + h x * spatialDivergence F x := by
  have h1 : fderiv ℝ h x (F x) = ∑ j, F x j * fderiv ℝ h x (EuclideanSpace.single j 1) := by
    conv_lhs => rw [← sum_smul_single (F x)]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h1, spatialDivergence, spatialDivergence, fderiv_fun_smul hh hF, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

private theorem div_add {F G : Space → Space} {x : Space} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    spatialDivergence (fun y => F y + G y) x = spatialDivergence F x + spatialDivergence G x := by
  simp [spatialDivergence, fderiv_fun_add hF hG, Finset.sum_add_distrib]

private theorem div_sub {F G : Space → Space} {x : Space} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    spatialDivergence (fun y => F y - G y) x = spatialDivergence F x - spatialDivergence G x := by
  simp [spatialDivergence, fderiv_fun_sub hF hG, Finset.sum_sub_distrib]

private theorem div_congr {F G : Space → Space} {x : Space} (h : F =ᶠ[𝓝 x] G) :
    spatialDivergence F x = spatialDivergence G x := by
  simp only [spatialDivergence, h.fderiv_eq]

private theorem div_continuous {F : Space → Space} (hF : ContDiff ℝ 1 F) :
    Continuous (spatialDivergence F) := by
  have h := hF.continuous_fderiv (by simp)
  unfold spatialDivergence
  fun_prop

private theorem div_support {F : Space → Space} (hc : HasCompactSupport F) :
    HasCompactSupport (spatialDivergence F) := by
  refine (hc.fderiv ℝ).mono fun x hx => ?_
  contrapose hx
  simp only [Function.mem_support, not_not] at hx ⊢
  simp [spatialDivergence, hx]

private theorem div_integrable {F : Space → Space} (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) : Integrable (spatialDivergence F) :=
  (div_continuous hF).integrable_of_hasCompactSupport (div_support hc)

private theorem tsupport_smul_subset (h : Space → ℝ) (F : Space → Space) :
    tsupport (fun x => h x • F x) ⊆ tsupport h :=
  closure_mono fun x hx => by
    contrapose hx
    simp only [Function.mem_support, not_not] at hx ⊢
    rw [hx, zero_smul]

private theorem integral_div_eq_zero {F : Space → Space} (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) : ∫ x, spatialDivergence F x = 0 := by
  have hcomp : ∀ j : Fin 3, ∫ x, (fderiv ℝ F x (EuclideanSpace.single j 1)) j = 0 := by
    intro j
    have hFj : ContDiff ℝ 1 fun x => F x j := by fun_prop
    have hcj : HasCompactSupport fun x => F x j :=
      hc.mono fun x hx => by
        contrapose hx
        simp only [Function.mem_support, not_not] at hx ⊢
        simp [hx]
    have he : ∀ x, (fderiv ℝ F x (EuclideanSpace.single j 1)) j =
        fderiv ℝ (fun x => F x j) x (EuclideanSpace.single j 1) := by
      intro x
      have h1 := ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp x
        (hF.differentiable (by simp) x).hasFDerivAt).fderiv
      have h2 : (⇑(EuclideanSpace.proj j : Space →L[ℝ] ℝ) ∘ F) = fun x => F x j := rfl
      rw [h2] at h1
      rw [h1]
      simp
    have hd : Integrable fun x => fderiv ℝ (fun x => F x j) x (EuclideanSpace.single j 1) :=
      ((hFj.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hcj.fderiv_apply ℝ _)
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
      (f := fun _ => (1 : ℝ)) (g := fun x => F x j) (v := EuclideanSpace.single j 1)
      (by simp) (by simpa using hd)
      (by simpa using hFj.continuous.integrable_of_hasCompactSupport hcj)
      (fun x _ => by fun_prop) (fun x _ => hFj.differentiable (by simp) x)
    simp_rw [he]
    simpa using h
  have hF' := hF.continuous_fderiv (by simp)
  unfold spatialDivergence
  rw [integral_finsetSum _ fun j _ => ?_]
  · exact Finset.sum_eq_zero fun j _ => hcomp j
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine (hc.fderiv ℝ).mono fun x hx => ?_
    contrapose hx
    simp only [Function.mem_support, not_not] at hx ⊢
    simp [hx]

/-! ### Fields tangent to a level set -/

private theorem deriv_transition_nonneg (s : ℝ) : 0 ≤ deriv Real.smoothTransition s :=
  Real.smoothTransition.monotone.deriv_nonneg

private theorem deriv_transition_ne {s : ℝ} (h : deriv Real.smoothTransition s ≠ 0) :
    0 < s ∧ s < 1 := by
  constructor
  · by_contra hs
    refine h (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_))
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hs)]
    exact Real.smoothTransition.nonneg y
  · by_contra hs
    refine h (IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_))
    rw [Real.smoothTransition.one_of_one_le (not_lt.1 hs)]
    exact Real.smoothTransition.le_one y

private theorem layer_identity {ψ : Space → ℝ} {G : Space → Space} (hψ : ContDiff ℝ 2 ψ)
    (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) (c : ℝ) :
    ∫ x, Real.smoothTransition (-(c * ψ x)) * spatialDivergence G x =
      ∫ x, c * deriv Real.smoothTransition (-(c * ψ x)) * fderiv ℝ ψ x (G x) := by
  have hS : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hχ : ContDiff ℝ 1 fun x => Real.smoothTransition (-(c * ψ x)) :=
    hS.comp (contDiff_const.mul hψ1).neg
  have hd : ∀ x v, fderiv ℝ (fun x => Real.smoothTransition (-(c * ψ x))) x v =
      -(c * deriv Real.smoothTransition (-(c * ψ x)) * fderiv ℝ ψ x v) := by
    intro x v
    have h2 := (hS.differentiable (by simp) (-(c * ψ x))).hasDerivAt.comp_hasFDerivAt x
      ((hψ1.differentiable (by simp) x).hasFDerivAt.const_mul c).fun_neg
    have h1 : HasFDerivAt (fun x => Real.smoothTransition (-(c * ψ x)))
        (deriv Real.smoothTransition (-(c * ψ x)) • -(c • fderiv ℝ ψ x)) x := h2
    rw [h1.fderiv]
    simp
    ring
  have h0 := integral_div_eq_zero (hχ.smul hG) hc.smul_left
  have h1 : ∀ x, spatialDivergence (fun y => Real.smoothTransition (-(c * ψ y)) • G y) x =
      Real.smoothTransition (-(c * ψ x)) * spatialDivergence G x -
        c * deriv Real.smoothTransition (-(c * ψ x)) * fderiv ℝ ψ x (G x) := by
    intro x
    rw [div_smul (hχ.differentiable (by simp) x) (hG.differentiable (by simp) x), hd]
    ring
  have hψ' := hψ1.continuous_fderiv (by simp)
  have hS' := hS.continuous_deriv (by simp)
  have hψc := hψ1.continuous
  have hGc := hG.continuous
  have i1 : Integrable fun x => Real.smoothTransition (-(c * ψ x)) * spatialDivergence G x :=
    (hχ.continuous.mul (div_continuous hG)).integrable_of_hasCompactSupport
      (div_support hc).mul_left
  have i2 : Integrable fun x =>
      c * deriv Real.smoothTransition (-(c * ψ x)) * fderiv ℝ ψ x (G x) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (hc.mono fun x hx => ?_)
    contrapose hx
    simp only [Function.mem_support, not_not] at hx ⊢
    simp [hx]
  have h2 : ∫ x, (Real.smoothTransition (-(c * ψ x)) * spatialDivergence G x -
      c * deriv Real.smoothTransition (-(c * ψ x)) * fderiv ℝ ψ x (G x)) = 0 := by
    rw [← h0]
    exact integral_congr_ae (Eventually.of_forall fun x => (h1 x).symm)
  rw [integral_sub i1 i2] at h2
  linarith

/-- A compactly supported field that is tangent to the boundary of a sublevel set has no flux
through it. -/
private theorem integral_div_tangent {ψ : Space → ℝ} {F : Space → Space} (hψ : ContDiff ℝ 2 ψ)
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (hreg : ∀ x ∈ tsupport F, x ∈ closure {y | ψ y < 0} → ψ x = 0 → fderiv ℝ ψ x ≠ 0)
    (htan : ∀ x ∈ closure {y | ψ y < 0}, ψ x = 0 → fderiv ℝ ψ x (F x) = 0) :
    ∫ x in {y | ψ y < 0}, spatialDivergence F x = 0 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ' := hψ1.continuous_fderiv (by simp)
  have hψ2 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hgrad : ContDiff ℝ 1 (gradient ψ) :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp hψ2
  have hgg : ∀ x, fderiv ℝ ψ x (gradient ψ x) = ‖fderiv ℝ ψ x‖ ^ 2 := by
    intro x
    have h1 : fderiv ℝ ψ x (gradient ψ x) = inner ℝ (gradient ψ x) (gradient ψ x) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h1, real_inner_self_eq_norm_sq, gradient, LinearIsometryEquiv.norm_map]
  obtain ⟨θ, hθ, hθc, -, hθ1, hθ01⟩ := exists_cutoff hc isOpen_univ (subset_univ _)
  have hG : ContDiff ℝ 1 fun x => θ x • gradient ψ x := (hθ.of_le (by simp)).smul hgrad
  have hGc : HasCompactSupport fun x => θ x • gradient ψ x := hθc.smul_right
  set C := ∫ x, |spatialDivergence (fun x => θ x • gradient ψ x) x| with hC
  have hC0 : 0 ≤ C := integral_nonneg fun x => abs_nonneg _
  let a : ℕ → Space → ℝ := fun n x =>
    ((n : ℝ) + 1) * deriv Real.smoothTransition (-(((n : ℝ) + 1) * ψ x))
  have ha0 : ∀ n x, 0 ≤ a n x := fun n x =>
    mul_nonneg (by positivity) (deriv_transition_nonneg _)
  have hS' : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  have hψc := hψ1.continuous
  have hac : ∀ n, Continuous (a n) := fun n => by
    simp only [a]; fun_prop
  have hθcont := hθ.continuous
  have hGi : ∀ n, Integrable fun x => a n x * (θ x * ‖fderiv ℝ ψ x‖ ^ 2) := fun n =>
    ((hac n).mul (hθcont.mul (hψ'.norm.pow 2))).integrable_of_hasCompactSupport
      (hθc.mul_right.mul_left)
  have hbound : ∀ n, ∫ x, a n x * (θ x * ‖fderiv ℝ ψ x‖ ^ 2) ≤ C := by
    intro n
    have h1 := layer_identity hψ hG hGc ((n : ℝ) + 1)
    have h2 : ∫ x, a n x * (θ x * ‖fderiv ℝ ψ x‖ ^ 2) =
        ∫ x, Real.smoothTransition (-(((n : ℝ) + 1) * ψ x)) *
          spatialDivergence (fun x => θ x • gradient ψ x) x := by
      rw [h1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [a, hgg]
    rw [h2, hC]
    refine integral_mono ?_ (div_integrable hG hGc).abs fun x => ?_
    · have hc1 := (Real.smoothTransition.continuous)
      have hc2 := div_continuous hG
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (div_support hGc).mul_left
    · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.smoothTransition.nonneg _)).trans
        (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _))
  have hlim : Tendsto (fun n : ℕ => ∫ x, Real.smoothTransition (-(((n : ℝ) + 1) * ψ x)) *
      spatialDivergence F x) atTop (𝓝 (∫ x in {y | ψ y < 0}, spatialDivergence F x)) := by
    rw [← integral_indicator (measurableSet_lt hψc.measurable measurable_const)]
    refine tendsto_integral_of_dominated_convergence (fun x => |spatialDivergence F x|)
      (fun n => ?_) (div_integrable hF hc).abs (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · have hc1 := (Real.smoothTransition.continuous)
      have hc2 := div_continuous hF
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
    · by_cases hx : ψ x < 0
      · rw [indicator_of_mem (by exact hx)]
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / -ψ x)
        filter_upwards [eventually_ge_atTop N] with n hn
        have h1 : 1 ≤ -(((n : ℝ) + 1) * ψ x) := by
          have h2 : 1 / -ψ x ≤ (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          rw [div_le_iff₀ (by linarith)] at h2
          linarith
        rw [Real.smoothTransition.one_of_one_le h1, one_mul]
      · rw [indicator_of_notMem (by exact hx)]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (not_lt.1 hx)
        linarith
  have hsmall : ∀ τ > 0, |∫ x in {y | ψ y < 0}, spatialDivergence F x| ≤ τ * C := by
    intro τ hτ
    have hev : ∀ᶠ n : ℕ in atTop, ∀ x, ‖a n x * fderiv ℝ ψ x (F x)‖ ≤
        τ * (a n x * (θ x * ‖fderiv ℝ ψ x‖ ^ 2)) := by
      have hA : IsCompact (tsupport F ∩ closure {y | ψ y < 0} ∩
          {x | τ * ‖fderiv ℝ ψ x‖ ^ 2 ≤ |fderiv ℝ ψ x (F x)|}) :=
        (hc.isCompact.inter_right isClosed_closure).inter_right
          (isClosed_le (by fun_prop) (hψ'.clm_apply hF.continuous).abs)
      obtain ⟨m, hm, hmA⟩ := hA.exists_forall_le' (f := fun x => -ψ x) (a := 0)
        hψc.neg.continuousOn (fun x hx => by
          have h1 : ψ x ≤ 0 := closure_minimal (fun y hy => (show ψ y < 0 from hy).le)
            (isClosed_le hψc continuous_const) hx.1.2
          rcases h1.lt_or_eq with h2 | h2
          · linarith
          · exfalso
            have h4 := hx.2
            simp only [mem_ofPred_eq, htan x hx.1.2 h2, abs_zero] at h4
            have h5 : 0 < ‖fderiv ℝ ψ x‖ := norm_pos_iff.2 (hreg x hx.1.1 hx.1.2 h2)
            have h6 : 0 < τ * ‖fderiv ℝ ψ x‖ ^ 2 := by positivity
            linarith)
      obtain ⟨N, hN⟩ := exists_nat_ge (1 / m)
      filter_upwards [eventually_ge_atTop N] with n hn x
      by_cases hx : x ∈ tsupport F
      swap
      · rw [image_eq_zero_of_notMem_tsupport hx, map_zero, mul_zero, norm_zero]
        exact mul_nonneg hτ.le (mul_nonneg (ha0 n x) (mul_nonneg (hθ01 x).1 (by positivity)))
      have hθx : θ x = 1 := hθ1.self_of_nhdsSet x hx
      by_cases hd : deriv Real.smoothTransition (-(((n : ℝ) + 1) * ψ x)) = 0
      · simp [a, hd]
      obtain ⟨h1, h2⟩ := deriv_transition_ne hd
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h3 : ψ x < 0 := by
        by_contra h
        have := mul_nonneg hn1.le (not_lt.1 h)
        linarith
      have h4 : |fderiv ℝ ψ x (F x)| ≤ τ * ‖fderiv ℝ ψ x‖ ^ 2 := by
        by_contra h5
        have h6 := hmA x ⟨⟨hx, subset_closure h3⟩, (not_le.1 h5).le⟩
        have h7 : 1 / m ≤ (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        rw [div_le_iff₀ hm] at h7
        have h8 := mul_le_mul_of_nonneg_left h6 hn1.le
        linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ha0 n x), hθx, one_mul]
      calc a n x * |fderiv ℝ ψ x (F x)| ≤ a n x * (τ * ‖fderiv ℝ ψ x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (ha0 n x)
        _ = _ := by ring
    refine le_of_tendsto hlim.abs ?_
    filter_upwards [hev] with n hn
    rw [layer_identity hψ hF hc]
    have h1 := norm_integral_le_of_norm_le ((hGi n).const_mul τ) (Eventually.of_forall hn)
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hbound n) hτ.le)
  by_contra hne
  have hpos := abs_pos.2 hne
  have h1 := hsmall (|∫ x in {y | ψ y < 0}, spatialDivergence F x| / (2 * (C + 1)))
    (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  nlinarith

/-! ### The surface measure near a point of a level set -/

private theorem hausdorff_image_le {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {K : ℝ≥0} {f : X → Y}
    {s : Set X} (h : LipschitzOnWith K f s) :
    (Measure.euclideanHausdorffMeasure 2 : Measure Y) (f '' s) ≤
      (K : ℝ≥0∞) ^ 2 * (Measure.euclideanHausdorffMeasure 2 : Measure X) s := by
  have h1 := h.hausdorffMeasure_image_le (d := ((2 : ℕ) : ℝ)) (by positivity)
  rw [ENNReal.rpow_natCast] at h1
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  calc _ ≤ _ := mul_le_mul_right h1 _
    _ = _ := by ring

/-- Two finite measures that are comparable up to the factor `L` integrate a function to almost
the same value. -/
private theorem integral_sub_le_of_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {L : ℝ} (hL : 0 ≤ L) (h1 : ν ≤ μ)
    (h2 : μ ≤ ENNReal.ofReal L • ν) {h : α → ℝ} (hh : Integrable h μ) :
    |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ (L - 1) * ∫ x, |h x| ∂μ := by
  have hν : Integrable h ν := hh.mono_measure h1
  have hρ : Integrable h (μ - ν) := hh.mono_measure Measure.sub_le
  have hsplit : ∀ k : α → ℝ, Integrable k μ →
      ∫ x, k x ∂μ = ∫ x, k x ∂(μ - ν) + ∫ x, k x ∂ν := by
    intro k hk
    rw [← integral_add_measure (hk.mono_measure Measure.sub_le) (hk.mono_measure h1),
      Measure.sub_add_cancel_of_le h1]
  have h3 : ∫ x, |h x| ∂μ ≤ L * ∫ x, |h x| ∂ν := by
    have h4 := integral_mono_measure h2 (Eventually.of_forall fun x => abs_nonneg (h x))
      (hν.abs.smul_measure ENNReal.ofReal_ne_top)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hL, smul_eq_mul] at h4
  have h5 := hsplit h hh
  have h6 := hsplit (fun x => |h x|) hh.abs
  have h7 : |∫ x, h x ∂(μ - ν)| ≤ ∫ x, |h x| ∂(μ - ν) := abs_integral_le_integral_abs
  have h8 : ∫ x, |h x| ∂ν ≤ ∫ x, |h x| ∂μ :=
    integral_mono_measure h1 (Eventually.of_forall fun x => abs_nonneg (h x)) hh.abs
  have h9 : 0 ≤ ∫ x, |h x| ∂ν := integral_nonneg fun x => abs_nonneg _
  have h10 : |∫ x, h x ∂ν - ∫ x, h x ∂μ| = |∫ x, h x ∂(μ - ν)| := by
    rw [h5, ← abs_neg]; congr 1; ring
  rw [h10]
  rcases le_or_gt 1 L with h11 | h11
  · nlinarith
  · nlinarith [integral_nonneg (μ := μ) fun x => abs_nonneg (h x)]

/-- Coordinates along a unit vector and in its orthogonal complement. -/
private noncomputable def lineCoord (n : Space) (p : ℝ × (ℝ ∙ n)ᗮ) : Space :=
  p.1 • n + (p.2 : Space)

private theorem lineCoord_equiv {n : Space} (hn : ‖n‖ = 1) :
    ∃ e : (ℝ × (ℝ ∙ n)ᗮ) ≃ᵐ Space, (∀ p, e p = lineCoord n p) ∧ MeasurePreserving e := by
  let e1 : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ n) := LinearIsometryEquiv.toSpanUnitSingleton n hn
  let e2 : (ℝ × (ℝ ∙ n)ᗮ) ≃ᵐ (ℝ ∙ n) × (ℝ ∙ n)ᗮ :=
    e1.toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
  have h2 : MeasurePreserving e2 :=
    e1.measurePreserving.prod (MeasurePreserving.id _)
  have h3 := (ℝ ∙ n).measurePreserving_measurableEquivProd (0 : Space)
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h3
  refine ⟨e2.trans ((ℝ ∙ n).measurableEquivProd (0 : Space)).symm, fun p => ?_, ?_⟩
  · rw [MeasurableEquiv.trans_apply, Submodule.measurableEquivProd_symm_apply, vadd_eq_add,
      add_zero]
    rfl
  · exact h2.trans (h3.symm _)

private theorem local_estimate {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) {x₀ n : Space}
    (h0 : ψ x₀ = 0) (hn : ‖n‖ = 1) {c : ℝ} (hc : 0 < c)
    (hD : ∀ v, fderiv ℝ ψ x₀ v = c * inner ℝ n v)
    [IsFiniteMeasure ((Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict
      {x | ψ x = 0})] {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set Space, IsOpen U ∧ x₀ ∈ U ∧ ∀ h : Space → ℝ, ContDiff ℝ 1 h → HasCompactSupport h →
      tsupport h ⊆ U →
      |(∫ x in {x | ψ x < 0}, fderiv ℝ h x n) -
          ∫ x in {x | ψ x = 0}, h x ∂(Measure.euclideanHausdorffMeasure 2)| ≤
        ε * ∫ x in {x | ψ x = 0}, |h x| ∂(Measure.euclideanHausdorffMeasure 2) := by
  obtain ⟨κ, hκ0, hκ4, hκε⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 6 * κ ≤ ε :=
    ⟨min (1 / 4) (ε / 6), by positivity, min_le_left _ _,
      by linarith [min_le_right (1 / 4) (ε / 6)]⟩
  -- strict differentiability at the base point
  obtain ⟨δ, hδ, hstrict⟩ : ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Metric.ball x₀ δ,
      |ψ x - ψ y - c * inner ℝ n (x - y)| ≤ c * κ * ‖x - y‖ := by
    have h1 : HasStrictFDerivAt ψ (fderiv ℝ ψ x₀) x₀ :=
      (hψ.contDiffAt (x := x₀)).hasStrictFDerivAt_fderiv one_ne_zero
    have h2 := h1.isLittleO.def (mul_pos hc hκ0)
    rw [nhds_prod_eq] at h2
    obtain ⟨δ, hδ, h3⟩ := (Metric.nhds_basis_ball.prod_self.eventually_iff).1 h2
    refine ⟨δ, hδ, fun x hx y hy => ?_⟩
    have h4 := h3 (x := (x, y)) ⟨hx, hy⟩
    simpa [hD, Real.norm_eq_abs] using h4
  set T := (ℝ ∙ n)ᗮ with hT
  let P : Space →L[ℝ] T := T.orthogonalProjectionOnto
  have hnT : ∀ y : T, inner ℝ n (y : Space) = 0 := fun y =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hPcoe : ∀ x, ((P x : T) : Space) = x - (inner ℝ n x : ℝ) • n := by
    intro x
    have h1 := Submodule.starProjection_orthogonal_val (K := ℝ ∙ n) x
    rw [Submodule.starProjection_unit_singleton ℝ hn] at h1
    exact h1
  have hPn : ∀ (r : ℝ) (y : T), P (r • n + (y : Space)) = y := by
    intro r y
    ext1
    rw [hPcoe, inner_add_right, inner_smul_right, hnn, hnT]
    simp
  have hdecomp : ∀ x, (inner ℝ n x : ℝ) • n + ((P x : T) : Space) = x := by
    intro x; rw [hPcoe]; abel
  obtain ⟨e, he, hem⟩ := lineCoord_equiv hn
  set ρ := δ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  let s₀ : ℝ := inner ℝ n x₀
  let y₀ : T := P x₀
  let B : Set T := Metric.ball y₀ ρ
  let U : Set Space := {x | |inner ℝ n x - s₀| < ρ ∧ P x ∈ B}
  have hUo : IsOpen U := by
    have h1 : Continuous fun x : Space => |inner ℝ n x - s₀| := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter (Metric.isOpen_ball.preimage P.continuous)
  have hx₀U : x₀ ∈ U := by
    refine ⟨?_, Metric.mem_ball_self hρ0⟩
    simpa [s₀] using hρ0
  have hsub : ∀ (r : ℝ) (y : T), r • n + (y : Space) - x₀ =
      (r - s₀) • n + ((y - y₀ : T) : Space) := by
    intro r y
    rw [Submodule.coe_sub, hPcoe, sub_smul]
    abel
  have hsubn : ∀ (r : ℝ) (y : T), |r - s₀| ≤ ρ → y ∈ B → ‖r • n + (y : Space) - x₀‖ < 2 * ρ := by
    intro r y hr hy
    rw [hsub]
    have h1 : ‖y - y₀‖ < ρ := by rwa [← dist_eq_norm]
    calc ‖(r - s₀) • n + ((y - y₀ : T) : Space)‖ ≤ ‖(r - s₀) • n‖ + ‖((y - y₀ : T) : Space)‖ :=
          norm_add_le _ _
      _ = |r - s₀| + ‖y - y₀‖ := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]; rfl
      _ < 2 * ρ := by linarith
  have hball : ∀ (r : ℝ) (y : T), |r - s₀| ≤ ρ → y ∈ B →
      r • n + (y : Space) ∈ Metric.ball x₀ δ := by
    intro r y hr hy
    rw [Metric.mem_ball, dist_eq_norm]
    have := hsubn r y hr hy
    linarith
  have hmono : ∀ y ∈ B, ∀ r r', |r - s₀| ≤ ρ → |r' - s₀| ≤ ρ → r < r' →
      ψ (r • n + (y : Space)) < ψ (r' • n + (y : Space)) := by
    intro y hy r r' hr hr' hlt
    have h1 := hstrict _ (hball r' y hr' hy) _ (hball r y hr hy)
    have h2 : r' • n + (y : Space) - (r • n + (y : Space)) = (r' - r) • n := by
      rw [sub_smul]; abel
    rw [h2, inner_smul_right, hnn, norm_smul, hn, Real.norm_eq_abs,
      abs_of_pos (sub_pos.2 hlt)] at h1
    have h3 := (abs_le.1 h1).1
    have h4 : 0 < c * (r' - r) := mul_pos hc (sub_pos.2 hlt)
    nlinarith
  have hend : ∀ y ∈ B, ∀ r, |r - s₀| = ρ →
      |ψ (r • n + (y : Space)) - c * (r - s₀)| ≤ c * ρ / 2 := by
    intro y hy r hr
    have h1 := hstrict _ (hball r y hr.le hy) x₀ (Metric.mem_ball_self hδ)
    have h2 := hsubn r y hr.le hy
    rw [h0, sub_zero, hsub, inner_add_right, inner_smul_right, hnn, hnT, ← hsub] at h1
    have h3 : c * κ * ‖r • n + (y : Space) - x₀‖ ≤ c * (1 / 4) * (2 * ρ) := by gcongr
    calc _ = |ψ (r • n + (y : Space)) - c * ((r - s₀) * 1 + 0)| := by simp
      _ ≤ _ := h1
      _ ≤ _ := h3
      _ = _ := by ring
  have hroot : ∀ y ∈ B, ∃ r, |r - s₀| < ρ ∧ ψ (r • n + (y : Space)) = 0 := by
    intro y hy
    have h1 := hend y hy (s₀ - ρ) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hρ0])
    have h2 := hend y hy (s₀ + ρ) (by rw [add_sub_cancel_left, abs_of_pos hρ0])
    have hcρ : 0 < c * ρ := mul_pos hc hρ0
    have h3 : ψ ((s₀ - ρ) • n + (y : Space)) < 0 := by
      have := (abs_le.1 h1).2
      nlinarith
    have h4 : 0 < ψ ((s₀ + ρ) • n + (y : Space)) := by
      have := (abs_le.1 h2).1
      nlinarith
    have hψc := hψ.continuous
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo (by linarith : s₀ - ρ ≤ s₀ + ρ)
      (f := fun r : ℝ => ψ (r • n + (y : Space))) (by fun_prop) ⟨h3, h4⟩
    exact ⟨r, abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩, hr0⟩
  choose! g hg1 hg0 using hroot
  let G : T → Space := fun y => g y • n + (y : Space)
  have hGin : ∀ y, inner ℝ n (G y) = g y := by
    intro y
    simp only [G]
    rw [inner_add_right, inner_smul_right, hnn, hnT]
    simp
  have hPG : ∀ y, P (G y) = y := fun y => hPn _ _
  have hGU : ∀ y ∈ B, G y ∈ U := fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [hGin]; exact hg1 y hy
    · rw [hPG]; exact hy
  have huniq : ∀ x ∈ U, ψ x = 0 → G (P x) = x := by
    intro x hx hx0
    have h1 : (inner ℝ n x : ℝ) = g (P x) := by
      have h2 := hdecomp x
      rcases lt_trichotomy (inner ℝ n x : ℝ) (g (P x)) with h | h | h
      · have := hmono _ hx.2 _ _ hx.1.le (hg1 _ hx.2).le h
        rw [h2, hx0, hg0 _ hx.2] at this
        exact absurd this (lt_irrefl _)
      · exact h
      · have := hmono _ hx.2 _ _ (hg1 _ hx.2).le hx.1.le h
        rw [h2, hx0, hg0 _ hx.2] at this
        exact absurd this (lt_irrefl _)
    simp only [G]
    rw [← h1, hdecomp]
  -- the graph is almost isometric
  have hGL : LipschitzOnWith (Real.toNNReal (1 + 2 * κ)) G B := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    have h1 := hstrict _ (hball _ y (hg1 y hy).le hy) _ (hball _ y' (hg1 y' hy').le hy')
    rw [hg0 y hy, hg0 y' hy', sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hc, mul_assoc] at h1
    have h2 := le_of_mul_le_mul_left h1 hc
    change |inner ℝ n (G y - G y')| ≤ κ * ‖G y - G y'‖ at h2
    have h3 : G y - G y' = (inner ℝ n (G y - G y') : ℝ) • n + ((y - y' : T) : Space) := by
      rw [inner_sub_right, hGin, hGin, sub_smul, Submodule.coe_sub]
      simp only [G]
      abel
    have h4 : ‖G y - G y'‖ ≤ κ * ‖G y - G y'‖ + ‖y - y'‖ := by
      calc ‖G y - G y'‖ = ‖(inner ℝ n (G y - G y') : ℝ) • n + ((y - y' : T) : Space)‖ := by
            rw [← h3]
        _ ≤ ‖(inner ℝ n (G y - G y') : ℝ) • n‖ + ‖((y - y' : T) : Space)‖ := norm_add_le _ _
        _ = |inner ℝ n (G y - G y')| + ‖y - y'‖ := by
            rw [norm_smul, hn, mul_one, Real.norm_eq_abs]; rfl
        _ ≤ _ := by linarith
    have h5 := norm_nonneg (G y - G y')
    have h6 := norm_nonneg (y - y')
    have h7 : ‖G y - G y'‖ * (1 - κ) ≤ ‖y - y'‖ := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 1 + 2 * κ)
    have h9 : 0 ≤ κ * (1 - 2 * κ) * ‖G y - G y'‖ :=
      mul_nonneg (mul_nonneg hκ0.le (by linarith)) h5
    nlinarith
  -- comparison of the two measures
  set σ : Measure Space := (Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict
    {x | ψ x = 0} with hσ
  have hKm : MeasurableSet {x | ψ x = 0} :=
    (isClosed_eq hψ.continuous continuous_const).measurableSet
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hvol : (Measure.euclideanHausdorffMeasure 2 : Measure T) = volume := by
    have h1 := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := T)
    have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    rwa [show Module.finrank ℝ T = 2 from Submodule.finrank_orthogonal_span_singleton hn0] at h1
  have hGm : AEMeasurable G (volume.restrict B) := hGL.continuousOn.aemeasurable hBm
  set ν : Measure Space := Measure.map G (volume.restrict B) with hν
  have hν1 : ν ≤ σ.restrict U := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply_of_aemeasurable hGm hA, Measure.restrict_apply' hBm,
      Measure.restrict_apply hA, Measure.restrict_apply (hA.inter hUo.measurableSet), ← hvol]
    have h1 : G ⁻¹' A ∩ B ⊆ P '' (A ∩ U ∩ {x | ψ x = 0}) := fun y hy =>
      ⟨G y, ⟨⟨hy.1, hGU y hy.2⟩, hg0 y hy.2⟩, hPG y⟩
    have h2 := hausdorff_image_le
      ((T.lipschitzWith_orthogonalProjectionOnto).lipschitzOnWith (s := A ∩ U ∩ {x | ψ x = 0}))
    rw [ENNReal.coe_one, one_pow, one_mul] at h2
    exact (measure_mono h1).trans h2
  have hν2 : σ.restrict U ≤ ENNReal.ofReal ((1 + 2 * κ) ^ 2) • ν := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply (hA.inter hUo.measurableSet),
      _root_.smul_apply, Measure.map_apply_of_aemeasurable hGm hA, Measure.restrict_apply' hBm,
      ← hvol, smul_eq_mul, ENNReal.ofReal_pow (by positivity)]
    have h1 : A ∩ U ∩ {x | ψ x = 0} ⊆ G '' (G ⁻¹' A ∩ B) := fun x hx => by
      have h3 := huniq x hx.1.2 hx.2
      refine ⟨P x, ⟨?_, hx.1.2.2⟩, h3⟩
      rw [mem_preimage, h3]
      exact hx.1.1
    exact (measure_mono h1).trans (hausdorff_image_le (hGL.mono inter_subset_right))
  have hνfin : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν1
  refine ⟨U, hUo, hx₀U, fun h hh hhc hhU => ?_⟩
  have hU0 : ∀ x, x ∉ U → h x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h1 => hx (hhU h1)
  have hU0' : ∀ x, x ∉ U → fderiv ℝ h x = 0 := fun x hx => by
    by_contra h1
    exact hx (hhU (support_fderiv_subset ℝ h1))
  have hmain : ∫ x in {x | ψ x < 0}, fderiv ℝ h x n = ∫ x, h x ∂ν := by
    have hψm : MeasurableSet {x | ψ x < 0} :=
      (isOpen_lt hψ.continuous continuous_const).measurableSet
    have hint : Integrable ({x | ψ x < 0}.indicator fun x => fderiv ℝ h x n) := by
      refine Integrable.indicator ?_ hψm
      exact ((hh.continuous_fderiv (by simp)).clm_apply
        continuous_const).integrable_of_hasCompactSupport (hhc.fderiv_apply ℝ n)
    rw [hν, integral_map hGm hh.continuous.aestronglyMeasurable, ← integral_indicator hψm,
      ← hem.integral_comp', Measure.volume_eq_prod, integral_prod_symm, ← integral_indicator hBm]
    swap
    · exact (hem.integrable_comp_emb e.measurableEmbedding).2 hint
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [he, lineCoord]
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have hk : ContDiff ℝ 1 fun r : ℝ => h (r • n + (y : Space)) := by fun_prop
      have hkc : HasCompactSupport fun r : ℝ => h (r • n + (y : Space)) := by
        refine HasCompactSupport.intro (isCompact_Icc (a := s₀ - ρ) (b := s₀ + ρ)) fun r hr => ?_
        refine hU0 _ fun h1 => hr ?_
        have h2 := h1.1
        rw [inner_add_right, inner_smul_right, hnn, hnT, mul_one, add_zero] at h2
        have h3 := abs_lt.1 h2
        exact ⟨by linarith, by linarith⟩
      have hk' : ∀ r, deriv (fun r : ℝ => h (r • n + (y : Space))) r =
          fderiv ℝ h (r • n + (y : Space)) n := by
        intro r
        have h1 : HasDerivAt (fun r : ℝ => r • n + (y : Space)) n r := by
          simpa using ((hasDerivAt_id r).smul_const n).add_const (y : Space)
        exact ((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h1).deriv
      have h2 : ∀ r : ℝ, ({x | ψ x < 0}.indicator (fun x => fderiv ℝ h x n) (r • n + (y : Space))) =
          (Iio (g y)).indicator (deriv fun r : ℝ => h (r • n + (y : Space))) r := by
        intro r
        by_cases hr : |r - s₀| < ρ
        · have h3 : ψ (r • n + (y : Space)) < 0 ↔ r < g y := by
            constructor
            · intro h4
              by_contra h5
              rcases (not_lt.1 h5).lt_or_eq with h6 | h6
              · have := hmono y hy _ _ (hg1 y hy).le hr.le h6
                rw [hg0 y hy] at this
                linarith
              · rw [← h6, hg0 y hy] at h4
                exact lt_irrefl _ h4
            · intro h4
              have := hmono y hy _ _ hr.le (hg1 y hy).le h4
              rwa [hg0 y hy] at this
          simp only [indicator, mem_ofPred_eq, mem_Iio, h3, hk']
        · have h3 : fderiv ℝ h (r • n + (y : Space)) = 0 := by
            refine hU0' _ fun h1 => hr ?_
            have h2 := h1.1
            rwa [inner_add_right, inner_smul_right, hnn, hnT, mul_one, add_zero] at h2
          simp only [indicator, hk', h3, _root_.zero_apply, ite_self]
      simp_rw [h2]
      rw [integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
        hkc.integral_Iic_deriv_eq hk]
    · rw [indicator_of_notMem hy]
      refine (integral_congr_ae (Eventually.of_forall fun r => ?_)).trans (integral_zero _ _)
      have h3 : fderiv ℝ h (r • n + (y : Space)) = 0 := by
        refine hU0' _ fun h1 => hy ?_
        have h2 := h1.2
        rwa [hPn] at h2
      simp [indicator, h3]
  have hres : ∀ k : Space → ℝ, (∀ x, x ∉ U → k x = 0) → ∫ x, k x ∂σ = ∫ x, k x ∂σ.restrict U :=
    fun k hk => (setIntegral_eq_integral_of_forall_compl_eq_zero hk).symm
  rw [hmain, hres h hU0, hres (fun x => |h x|) fun x hx => by simp [hU0 x hx]]
  have hhi : Integrable h (σ.restrict U) :=
    hh.continuous.integrable_of_hasCompactSupport hhc
  refine (integral_sub_le_of_le (by positivity) hν1 hν2 hhi).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => abs_nonneg _)
  nlinarith

/-! ### The divergence theorem on a sublevel set -/

/-- The unit normal of a level set. -/
private noncomputable def nrm (ψ : Space → ℝ) (x : Space) : Space :=
  ‖gradient ψ x‖⁻¹ • gradient ψ x

private theorem fderiv_eq_inner_gradient (ψ : Space → ℝ) (x v : Space) :
    fderiv ℝ ψ x v = inner ℝ (gradient ψ x) v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

private theorem norm_nrm_le (ψ : Space → ℝ) (x : Space) : ‖nrm ψ x‖ ≤ 1 := by
  rw [nrm, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

private theorem flux_integrable {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) {μ : Measure Space}
    [IsFiniteMeasure μ] {F : Space → Space} (hF : Continuous F) (hc : HasCompactSupport F) :
    Integrable (fun x => inner ℝ (F x) (nrm ψ x)) μ := by
  have hg : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  have hm : Measurable (nrm ψ) := hg.measurable.norm.inv.smul hg.measurable
  refine Integrable.mono (hF.integrable_of_hasCompactSupport hc)
    (Measurable.inner hF.measurable hm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  calc ‖(inner ℝ (F x) (nrm ψ x) : ℝ)‖ ≤ ‖F x‖ * ‖nrm ψ x‖ := norm_inner_le_norm _ _
    _ ≤ ‖F x‖ * 1 := by gcongr; exact norm_nrm_le ψ x
    _ = ‖F x‖ := mul_one _

/-- Near each point of the level set, the flux identity holds up to a small relative error. -/
private theorem local_flux {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hreg : ∀ x, ψ x = 0 → fderiv ℝ ψ x ≠ 0)
    [IsFiniteMeasure ((Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict
      {x | ψ x = 0})] {x₀ : Space} (h0 : ψ x₀ = 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ U : Set Space, IsOpen U ∧ x₀ ∈ U ∧ ∀ F : Space → Space, ContDiff ℝ 1 F →
      HasCompactSupport F → tsupport F ⊆ U →
      |(∫ x in {x | ψ x < 0}, spatialDivergence F x) -
          ∫ x in {x | ψ x = 0}, inner ℝ (F x) (nrm ψ x) ∂(Measure.euclideanHausdorffMeasure 2)| ≤
        3 * ε * ∫ x in {x | ψ x = 0}, ‖F x‖ ∂(Measure.euclideanHausdorffMeasure 2) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ' := hψ1.continuous_fderiv (by simp)
  have hψ2 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hgc : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp hψ'
  have hg0 : gradient ψ x₀ ≠ 0 := by
    intro h
    refine hreg x₀ h0 (ContinuousLinearMap.ext fun v => ?_)
    rw [fderiv_eq_inner_gradient, h, inner_zero_left, _root_.zero_apply]
  have hc : 0 < ‖gradient ψ x₀‖ := norm_pos_iff.2 hg0
  set n := nrm ψ x₀ with hn
  have hn1 : ‖n‖ = 1 := by
    rw [hn, nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have hD : ∀ v, fderiv ℝ ψ x₀ v = ‖gradient ψ x₀‖ * inner ℝ n v := by
    intro v
    rw [fderiv_eq_inner_gradient, hn, nrm, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul]
  obtain ⟨U, hU, hx₀, hest⟩ := local_estimate hψ1 h0 hn1 hc hD hε
  have hdn : fderiv ℝ ψ x₀ n = ‖gradient ψ x₀‖ := by
    rw [hD, real_inner_self_eq_norm_sq, hn1]; norm_num
  have hdc : Continuous fun x => fderiv ℝ ψ x n := hψ'.clm_apply continuous_const
  let V : Set Space := {x | 0 < fderiv ℝ ψ x n} ∩ {x | ‖gradient ψ x‖ < (1 + ε) * fderiv ℝ ψ x n}
  have hV : IsOpen V := (isOpen_lt continuous_const hdc).inter
    (isOpen_lt hgc.norm (continuous_const.mul hdc))
  have hx₀V : x₀ ∈ V := by
    constructor
    · simpa [hdn] using hg0
    · change ‖gradient ψ x₀‖ < (1 + ε) * fderiv ℝ ψ x₀ n
      rw [hdn]; nlinarith
  refine ⟨U ∩ V, hU.inter hV, ⟨hx₀, hx₀V⟩, fun F hF hFc hFU => ?_⟩
  let h : Space → ℝ := fun x => fderiv ℝ ψ x (F x) / fderiv ℝ ψ x n
  have hsupp : Function.support h ⊆ Function.support F := fun x hx => by
    contrapose hx
    simp only [Function.mem_support, not_not] at hx ⊢
    simp [h, hx]
  have hhc : HasCompactSupport h := hFc.mono hsupp
  have hhU : tsupport h ⊆ U := (closure_mono hsupp).trans (hFU.trans inter_subset_left)
  have hh : ContDiff ℝ 1 h := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport F
    · have h1 : 0 < fderiv ℝ ψ x n := (hFU hx).2.1
      exact ((hψ2.clm_apply hF).contDiffAt).div (hψ2.clm_apply contDiff_const).contDiffAt h1.ne'
    · have h1 : h =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hx] with y hy
        simp [h, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  -- the tangential part has no flux
  have hF' : ContDiff ℝ 1 fun x => F x - h x • n := hF.sub (hh.smul contDiff_const)
  have hFc' : HasCompactSupport fun x => F x - h x • n := hFc.sub hhc.smul_right
  have htan := integral_div_tangent hψ hF' hFc' (fun x _ _ hx => hreg x hx) fun x _ _ => by
    by_cases hx : x ∈ tsupport F
    · have h1 : 0 < fderiv ℝ ψ x n := (hFU hx).2.1
      simp only [h, map_sub, map_smul, smul_eq_mul]
      field_simp
      ring
    · simp [h, image_eq_zero_of_notMem_tsupport hx]
  have hdiv : ∀ x, spatialDivergence (fun x => F x - h x • n) x =
      spatialDivergence F x - fderiv ℝ h x n := by
    intro x
    have h1 : spatialDivergence (fun _ : Space => n) x = 0 := by simp [spatialDivergence]
    rw [div_sub (hF.differentiable (by simp) x) (by
        have := hh.differentiable (by simp) x
        fun_prop),
      div_smul (hh.differentiable (by simp) x) (by fun_prop), h1, mul_zero, add_zero]
  simp_rw [hdiv] at htan
  have hhi : Integrable fun x => fderiv ℝ h x n :=
    ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hhc.fderiv_apply ℝ n)
  rw [integral_sub (div_integrable hF hFc).integrableOn hhi.integrableOn, sub_eq_zero] at htan
  rw [htan]
  set σ := (Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict {x | ψ x = 0} with hσ
  have hest1 := hest h hh hhc hhU
  have hFi : Integrable (fun x => ‖F x‖) σ :=
    hF.continuous.norm.integrable_of_hasCompactSupport hFc.norm
  have hhσ : Integrable h σ := hh.continuous.integrable_of_hasCompactSupport hhc
  -- pointwise comparison of `h` with the normal component
  have hpt : ∀ x, |h x| ≤ 2 * ‖F x‖ ∧ |h x - inner ℝ (F x) (nrm ψ x)| ≤ ε * ‖F x‖ := by
    intro x
    by_cases hx : x ∈ tsupport F
    · have h1 : 0 < fderiv ℝ ψ x n := (hFU hx).2.1
      have h2 : ‖gradient ψ x‖ < (1 + ε) * fderiv ℝ ψ x n := (hFU hx).2.2
      have h3 : fderiv ℝ ψ x n ≤ ‖gradient ψ x‖ := by
        rw [fderiv_eq_inner_gradient]
        calc inner ℝ (gradient ψ x) n ≤ ‖gradient ψ x‖ * ‖n‖ := real_inner_le_norm _ _
          _ = _ := by rw [hn1, mul_one]
      have h4 : 0 < ‖gradient ψ x‖ := h1.trans_le h3
      set q : ℝ := inner ℝ (F x) (nrm ψ x) with hq
      have h5 : |q| ≤ ‖F x‖ := by
        calc |q| ≤ ‖F x‖ * ‖nrm ψ x‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖F x‖ * 1 := by gcongr; exact norm_nrm_le ψ x
          _ = ‖F x‖ := mul_one _
      have h6 : h x = q * (‖gradient ψ x‖ / fderiv ℝ ψ x n) := by
        simp only [h, hq, nrm]
        rw [fderiv_eq_inner_gradient ψ x (F x), real_inner_smul_right, real_inner_comm (F x)]
        field_simp
      have h7 : 1 ≤ ‖gradient ψ x‖ / fderiv ℝ ψ x n := (one_le_div h1).2 h3
      have h8 : ‖gradient ψ x‖ / fderiv ℝ ψ x n ≤ 1 + ε := (div_le_iff₀ h1).2 h2.le
      constructor
      · rw [h6, abs_mul, abs_of_pos (by linarith : 0 < ‖gradient ψ x‖ / fderiv ℝ ψ x n)]
        nlinarith [abs_nonneg q, norm_nonneg (F x)]
      · have h9 : h x - q = q * (‖gradient ψ x‖ / fderiv ℝ ψ x n - 1) := by rw [h6]; ring
        rw [h9, abs_mul, abs_of_nonneg (by linarith : 0 ≤ ‖gradient ψ x‖ / fderiv ℝ ψ x n - 1)]
        nlinarith [abs_nonneg q, norm_nonneg (F x)]
    · simp [h, image_eq_zero_of_notMem_tsupport hx]
  have h1 : ∫ x, |h x| ∂σ ≤ 2 * ∫ x, ‖F x‖ ∂σ := by
    rw [← integral_const_mul]
    exact integral_mono hhσ.abs (hFi.const_mul 2) fun x => (hpt x).1
  have h2 : |∫ x, h x ∂σ - ∫ x, inner ℝ (F x) (nrm ψ x) ∂σ| ≤ ε * ∫ x, ‖F x‖ ∂σ := by
    rw [← integral_sub hhσ (flux_integrable hψ hF.continuous hFc), ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hFi.const_mul ε) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (hpt x).2)
  have h3 := abs_sub_le (∫ x in {x | ψ x < 0}, fderiv ℝ h x n) (∫ x, h x ∂σ)
    (∫ x, inner ℝ (F x) (nrm ψ x) ∂σ)
  have h4 : ε * ∫ x, |h x| ∂σ ≤ ε * (2 * ∫ x, ‖F x‖ ∂σ) := mul_le_mul_of_nonneg_left h1 hε.le
  linarith

private theorem div_sum {ι : Type*} (s : Finset ι) {F : ι → Space → Space} {x : Space}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    spatialDivergence (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, spatialDivergence (F i) x := by
  simp only [spatialDivergence, fderiv_fun_sum hF, _root_.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  exact Finset.sum_comm

/-- **The divergence theorem** on the sublevel set of a regular function whose zero set is
compact with finite area. -/
private theorem gauss_green {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hreg : ∀ x, ψ x = 0 → fderiv ℝ ψ x ≠ 0) (hK : IsCompact {x | ψ x = 0})
    [IsFiniteMeasure ((Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict
      {x | ψ x = 0})] {F : Space → Space} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∫ x in {x | ψ x < 0}, spatialDivergence F x =
      ∫ x in {x | ψ x = 0}, inner ℝ (F x) (nrm ψ x) ∂(Measure.euclideanHausdorffMeasure 2) := by
  set σ := (Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict {x | ψ x = 0} with hσ
  set M := ∫ x, ‖F x‖ ∂σ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun x => norm_nonneg _
  have hKm : MeasurableSet {x | ψ x = 0} := hK.isClosed.measurableSet
  have hFi : Integrable (fun x => ‖F x‖) σ :=
    hF.continuous.norm.integrable_of_hasCompactSupport hc.norm
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |(∫ x in {x | ψ x < 0}, spatialDivergence F x) - ∫ x, inner ℝ (F x) (nrm ψ x) ∂σ| ≤
        3 * ε * M := by
    intro ε hε hε1
    choose! U hU hxU hest using fun (x : Space) (hx : ψ x = 0) =>
      local_flux hψ hreg hx hε hε1
    obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover U fun x hx => (hU x hx).mem_nhds (hxU x hx)
    obtain ⟨φ, hφ0, hφU, hφ1⟩ := testFunction_partitionOfUnity hK
      (U := fun i : t => ⟨U i, hU i (ht i i.2)⟩) (fun x hx => by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
        exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
    have hφs : ∀ i, ContDiff ℝ 1 (φ i) := fun i => (φ i).contDiff.of_le (by simp)
    have hφc : ∀ i, HasCompactSupport (φ i) := fun i => (φ i).hasCompactSupport
    let f : t → Space → Space := fun i x => φ i x • F x
    have hf : ∀ i, ContDiff ℝ 1 (f i) := fun i => (hφs i).smul hF
    have hfc : ∀ i, HasCompactSupport (f i) := fun i => (hφc i).smul_right
    have hfU : ∀ i, tsupport (f i) ⊆ U i := fun i =>
      (tsupport_smul_subset (φ i) F).trans (hφU i)
    have hg : ContDiff ℝ 1 fun x => F x - ∑ i, f i x := hF.sub (ContDiff.sum fun i _ => hf i)
    have hgc : HasCompactSupport fun x => F x - ∑ i, f i x := by
      refine hc.mono fun x hx => ?_
      contrapose hx
      simp only [Function.mem_support, not_not] at hx ⊢
      simp [f, hx]
    have hg0 : ∀ x, ψ x = 0 → F x - ∑ i, f i x = 0 := by
      intro x hx
      simp only [f, ← Finset.sum_smul]
      rw [hφ1 x hx, one_smul, sub_self]
    have h1 := integral_div_tangent hψ hg hgc (fun x _ _ hx => hreg x hx)
      fun x _ hx => by rw [hg0 x hx, map_zero]
    have hdiv : ∀ x, spatialDivergence (fun x => F x - ∑ i, f i x) x =
        spatialDivergence F x - ∑ i, spatialDivergence (f i) x := by
      intro x
      rw [div_sub (hF.differentiable (by simp) x)
        ((ContDiff.sum fun i _ => hf i).differentiable (by simp) x),
        div_sum _ fun i _ => (hf i).differentiable (by simp) x]
    simp_rw [hdiv] at h1
    rw [integral_sub (div_integrable hF hc).integrableOn
      (integrable_finsetSum _ fun i _ => (div_integrable (hf i) (hfc i)).integrableOn),
      integral_finsetSum _ fun i _ => (div_integrable (hf i) (hfc i)).integrableOn,
      sub_eq_zero] at h1
    have hae : ∀ᵐ x ∂σ, ψ x = 0 := ae_restrict_mem hKm
    have h2 : ∫ x, inner ℝ (F x) (nrm ψ x) ∂σ = ∑ i, ∫ x, inner ℝ (f i x) (nrm ψ x) ∂σ := by
      rw [← integral_finsetSum _ fun i _ => flux_integrable hψ (hf i).continuous (hfc i)]
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      simp only [f, real_inner_smul_left, ← Finset.sum_mul]
      rw [hφ1 x hx, one_mul]
    have h3 : ∑ i, ∫ x, ‖f i x‖ ∂σ = M := by
      rw [← integral_finsetSum _ fun i _ =>
        (hf i).continuous.norm.integrable_of_hasCompactSupport (hfc i).norm]
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      simp only [f, norm_smul, ← Finset.sum_mul, Real.norm_eq_abs, abs_of_nonneg (hφ0 _ _)]
      rw [hφ1 x hx, one_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    calc |∑ i, ((∫ x in {x | ψ x < 0}, spatialDivergence (f i) x) -
          ∫ x, inner ℝ (f i x) (nrm ψ x) ∂σ)|
        ≤ ∑ i, |(∫ x in {x | ψ x < 0}, spatialDivergence (f i) x) -
          ∫ x, inner ℝ (f i x) (nrm ψ x) ∂σ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 3 * ε * ∫ x, ‖f i x‖ ∂σ := Finset.sum_le_sum fun i _ =>
          hest i (ht i i.2) (f i) (hf i) (hfc i) (hfU i)
      _ = 3 * ε * M := by rw [← Finset.mul_sum, h3]
  rw [← sub_eq_zero]
  by_contra hne
  have hpos := abs_pos.2 hne
  set I := |(∫ x in {x | ψ x < 0}, spatialDivergence F x) - ∫ x, inner ℝ (F x) (nrm ψ x) ∂σ|
  have h1 := key (min 1 (I / (6 * (M + 1)))) (by positivity) (min_le_left _ _)
  have h2 : 3 * min 1 (I / (6 * (M + 1))) * M ≤ 3 * (I / (6 * (M + 1))) * M := by
    gcongr
    exact min_le_right _ _
  have h3 : 3 * (I / (6 * (M + 1))) * M ≤ I / 2 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-! ### The divergence theorem on the two fluid regions -/

/-- A field that is `C¹` near a compact set agrees near it with a compactly supported `C¹` field. -/
private theorem exists_extension {L W : Set Space} (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W)
    {F : Space → Space} (hF : ∀ x ∈ L, ContDiffAt ℝ 1 F x) :
    ∃ G : Space → Space, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ tsupport G ⊆ W ∧
      ∀ᶠ x in 𝓝ˢ L, G x = F x := by
  have hO : IsOpen {x | ContDiffAt ℝ 1 F x} :=
    isOpen_iff_mem_nhds.2 fun x hx => ContDiffAt.eventually hx (by simp)
  obtain ⟨θ, hθ, hθc, hθU, hθ1, -⟩ := exists_cutoff hL (hW.inter hO) (subset_inter hLW hF)
  have hs := tsupport_smul_subset θ F
  refine ⟨fun x => θ x • F x, ?_, hθc.smul_right, hs.trans (hθU.trans inter_subset_left), ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport θ
    · exact (hθ.of_le (by simp)).contDiffAt.smul (hθU hx).2
    · refine (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · filter_upwards [hθ1] with x hx
    rw [hx, one_smul]

private theorem div_eq_zero_of_notMem {F : Space → Space} {x : Space} (hx : x ∉ tsupport F) :
    spatialDivergence F x = 0 := by
  have h1 : F =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [div_congr h1]
  simp [spatialDivergence]

/-- The divergence theorem in the inner region. -/
private theorem inner_region {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hreg : ∀ x, ψ x = 0 → fderiv ℝ ψ x ≠ 0) (hK : IsCompact {x | ψ x = 0})
    [IsFiniteMeasure ((Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict
      {x | ψ x = 0})] {D : Set Space} (hD : IsOpen D) (hDc : IsCompact (closure D))
    (hLD : closure (D ∩ {x | ψ x < 0}) ⊆ D) (hKL : {x | ψ x = 0} ⊆ closure (D ∩ {x | ψ x < 0}))
    {F : Space → Space} (hF : ∀ x ∈ closure (D ∩ {x | ψ x < 0}), ContDiffAt ℝ 1 F x) :
    IntegrableOn (spatialDivergence F) (D ∩ {x | ψ x < 0}) ∧
    IntegrableOn (fun x => inner ℝ (F x) (nrm ψ x)) {x | ψ x = 0}
      (Measure.euclideanHausdorffMeasure 2) ∧
    ∫ x in D ∩ {x | ψ x < 0}, spatialDivergence F x =
      ∫ x in {x | ψ x = 0}, inner ℝ (F x) (nrm ψ x) ∂(Measure.euclideanHausdorffMeasure 2) := by
  have hL : IsCompact (closure (D ∩ {x | ψ x < 0})) :=
    hDc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  obtain ⟨G, hG, hGc, hGD, hGF⟩ := exists_extension hL hD hLD hF
  have hm : MeasurableSet {x | ψ x < 0} := (isOpen_lt hψ.continuous continuous_const).measurableSet
  have hR : MeasurableSet (D ∩ {x | ψ x < 0}) := hD.measurableSet.inter hm
  have hev := eventually_nhdsSet_iff_forall.1 hGF
  have h1 : EqOn (spatialDivergence G) (spatialDivergence F) (D ∩ {x | ψ x < 0}) := fun x hx =>
    div_congr (hev x (subset_closure hx))
  have h2 : EqOn (fun x => (inner ℝ (G x) (nrm ψ x) : ℝ)) (fun x => inner ℝ (F x) (nrm ψ x))
      {x | ψ x = 0} := fun x hx => by
    simp only [(hev x (hKL hx)).self_of_nhds]
  refine ⟨(div_integrable hG hGc).integrableOn.congr_fun h1 hR,
    IntegrableOn.congr_fun (flux_integrable hψ hG.continuous hGc) h2 hK.isClosed.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun hR h1, ← setIntegral_congr_fun hK.isClosed.measurableSet h2,
    ← gauss_green hψ hreg hK hG hGc]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm inter_subset_right
    fun x hx => ?_).symm
  exact div_eq_zero_of_notMem fun h => hx.2 ⟨hGD h, hx.1⟩

/-- The part of a flux through the membrane, seen from the outer region. -/
private theorem outer_near {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hreg : ∀ x, ψ x = 0 → fderiv ℝ ψ x ≠ 0) (hK : IsCompact {x | ψ x = 0})
    [hfin : IsFiniteMeasure ((Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict
      {x | ψ x = 0})] {D : Set Space} {θ : Space → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hθc : HasCompactSupport θ) (hθD : tsupport θ ⊆ D) (hθ1 : ∀ x, ψ x = 0 → θ x = 1)
    {G : Space → Space} (hG : ContDiff ℝ 1 G) :
    ∫ x in D ∩ {x | 0 < ψ x}, spatialDivergence (fun x => θ x • G x) x =
      -∫ x in {x | ψ x = 0}, inner ℝ (G x) (nrm ψ x) ∂(Measure.euclideanHausdorffMeasure 2) := by
  have hP : IsOpen {x | 0 < ψ x} := isOpen_lt continuous_const hψ.continuous
  have hset0 : {x | (-ψ) x = 0} = {x | ψ x = 0} := by ext x; simp
  have hset1 : {x | (-ψ) x < 0} = {x | 0 < ψ x} := by ext x; simp
  have hfin' : IsFiniteMeasure ((Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict
    {x | (-ψ) x = 0}) := by rwa [hset0]
  have h3 := gauss_green (ψ := -ψ) hψ.neg (fun x hx => by
    rw [fderiv_neg, neg_ne_zero]
    exact hreg x (by simpa using hx)) (by rwa [hset0]) (hθ.smul hG) hθc.smul_right
  rw [hset0, hset1] at h3
  have h4 : ∫ x in {x | 0 < ψ x}, spatialDivergence (fun x => θ x • G x) x =
      ∫ x in D ∩ {x | 0 < ψ x}, spatialDivergence (fun x => θ x • G x) x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hP.measurableSet inter_subset_right
      fun x hx => div_eq_zero_of_notMem fun h => hx.2 ⟨hθD (tsupport_smul_subset θ G h), hx.1⟩
  refine h4.symm.trans (h3.trans ?_)
  rw [← integral_neg]
  refine setIntegral_congr_fun hK.isClosed.measurableSet fun x hx => ?_
  have h5 : gradient (-ψ) x = -gradient ψ x := by simp [gradient, fderiv_neg]
  simp only [Pi.smul_apply', hθ1 x hx, one_smul, nrm, h5, norm_neg, smul_neg, inner_neg_right]

/-- A field that vanishes near the membrane and is tangent to the outer wall has no net flux out
of the outer region. -/
private theorem outer_away {ψ o : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) (ho : ContDiff ℝ 2 o)
    (horeg : ∀ x ∈ frontier {x | o x < 0}, fderiv ℝ o x ≠ 0)
    {F : Space → Space} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hF0 : ∀ x, ψ x = 0 → ∀ᶠ y in 𝓝 x, F y = 0)
    (htan : ∀ x ∈ frontier {x | o x < 0}, x ∈ closure ({x | o x < 0} ∩ {x | 0 < ψ x}) →
      fderiv ℝ o x (F x) = 0) :
    ∫ x in {x | o x < 0} ∩ {x | 0 < ψ x}, spatialDivergence F x = 0 := by
  classical
  have hD : IsOpen {x | o x < 0} := isOpen_lt ho.continuous continuous_const
  have hP : IsOpen {x | 0 < ψ x} := isOpen_lt continuous_const hψ.continuous
  let H : Space → Space := fun x => if 0 < ψ x then F x else 0
  have hHpos : ∀ x, 0 < ψ x → H =ᶠ[𝓝 x] F := fun x hx => by
    filter_upwards [hP.mem_nhds hx] with y hy
    simp [H, show 0 < ψ y from hy]
  have hHneg : ∀ x, ¬ 0 < ψ x → H =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    rcases (not_lt.1 hx).lt_or_eq with h | h
    · filter_upwards [(isOpen_lt hψ.continuous continuous_const).mem_nhds h] with y hy
      simp [H, not_lt.2 (show ψ y < 0 from hy).le]
    · filter_upwards [hF0 x h] with y hy
      simp [H, hy]
  have hH : ContDiff ℝ 1 H := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : 0 < ψ x
    · exact hF.contDiffAt.congr_of_eventuallyEq (hHpos x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hHneg x hx)
  have hHc : HasCompactSupport H := by
    refine hFc.mono fun x hx => ?_
    contrapose hx
    simp only [Function.mem_support, not_not] at hx ⊢
    simp [H, hx]
  have hfr : ∀ x ∈ closure {x | o x < 0}, o x = 0 → x ∈ frontier {x | o x < 0} := fun x hx h0 => by
    rw [hD.frontier_eq]
    exact ⟨hx, fun h => absurd h0 (ne_of_lt h)⟩
  have hB1 := integral_div_tangent ho hH hHc (fun x _ hx h0 => horeg x (hfr x hx h0))
    fun x hx h0 => by
      by_cases hx1 : 0 < ψ x
      · have h3 : x ∈ closure ({x | o x < 0} ∩ {x | 0 < ψ x}) := by
          rw [inter_comm]
          exact hP.inter_closure ⟨hx1, hx⟩
        rw [(hHpos x hx1).self_of_nhds]
        exact htan x (hfr x hx h0) h3
      · rw [(hHneg x hx1).self_of_nhds, map_zero]
  have h3 : ∫ x in {x | o x < 0}, spatialDivergence H x =
      ∫ x in {x | o x < 0} ∩ {x | 0 < ψ x}, spatialDivergence H x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet inter_subset_left
      fun x hx => by
        rw [div_congr (hHneg x fun h => hx.2 ⟨hx.1, h⟩)]
        simp [spatialDivergence]
  have h4 : ∫ x in {x | o x < 0} ∩ {x | 0 < ψ x}, spatialDivergence H x =
      ∫ x in {x | o x < 0} ∩ {x | 0 < ψ x}, spatialDivergence F x :=
    setIntegral_congr_fun (hD.inter hP).measurableSet fun x hx => div_congr (hHpos x hx.2)
  exact h4.symm.trans (h3.symm.trans hB1)

/-- The divergence theorem in the outer region, for a global field tangent to the outer wall. -/
private theorem outer_global {ψ o : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) (ho : ContDiff ℝ 2 o)
    (hreg : ∀ x, ψ x = 0 → fderiv ℝ ψ x ≠ 0) (hK : IsCompact {x | ψ x = 0})
    [IsFiniteMeasure ((Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict
      {x | ψ x = 0})] (horeg : ∀ x ∈ frontier {x | o x < 0}, fderiv ℝ o x ≠ 0)
    (hKD : {x | ψ x = 0} ⊆ {x | o x < 0}) {G : Space → Space} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G)
    (htan : ∀ x ∈ frontier {x | o x < 0}, x ∈ closure ({x | o x < 0} ∩ {x | 0 < ψ x}) →
      fderiv ℝ o x (G x) = 0) :
    ∫ x in {x | o x < 0} ∩ {x | 0 < ψ x}, spatialDivergence G x =
      -∫ x in {x | ψ x = 0}, inner ℝ (G x) (nrm ψ x) ∂(Measure.euclideanHausdorffMeasure 2) := by
  have hD : IsOpen {x | o x < 0} := isOpen_lt ho.continuous continuous_const
  obtain ⟨θ, hθ', hθc, hθD, hθ1, -⟩ := exists_cutoff hK hD hKD
  have hθ : ContDiff ℝ 1 θ := hθ'.of_le (by simp)
  have hθev := eventually_nhdsSet_iff_forall.1 hθ1
  have hB : ContDiff ℝ 1 fun x => (1 - θ x) • G x := (contDiff_const.sub hθ).smul hG
  have hBc : HasCompactSupport fun x => (1 - θ x) • G x := hGc.mono fun x hx => by
    contrapose hx
    simp only [Function.mem_support, not_not] at hx ⊢
    rw [hx, smul_zero]
  have hA : ContDiff ℝ 1 fun x => θ x • G x := hθ.smul hG
  have hAc : HasCompactSupport fun x => θ x • G x := hθc.smul_right
  have hA1 := outer_near hψ hreg hK hθ hθc hθD (fun x hx => (hθev x hx).self_of_nhds) hG
  have hB2 := outer_away hψ ho horeg hB hBc
    (fun x hx => (hθev x hx).mono fun y hy => by simp only [hy, sub_self, zero_smul])
    fun x hx h3 => by
      have h4 : fderiv ℝ o x ((1 - θ x) • G x) = 0 := by
        rw [ContinuousLinearMap.map_smul, htan x hx h3, smul_zero]
      exact h4
  have h4 : (fun y => θ y • G y + (1 - θ y) • G y) = G := funext fun y => by
    rw [← add_smul, add_sub_cancel, one_smul]
  have hpt : spatialDivergence G = fun x => spatialDivergence (fun x => θ x • G x) x +
      spatialDivergence (fun x => (1 - θ x) • G x) x := funext fun x => by
    have h5 := div_add (hA.differentiable (by simp) x) (hB.differentiable (by simp) x)
    rwa [h4] at h5
  rw [hpt, integral_add (div_integrable hA hAc).integrableOn (div_integrable hB hBc).integrableOn,
    hA1, hB2, add_zero]

/-- The divergence theorem in the outer region, for a field tangent to the outer wall. -/
private theorem outer_region {ψ o : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) (ho : ContDiff ℝ 2 o)
    (hreg : ∀ x, ψ x = 0 → fderiv ℝ ψ x ≠ 0) (hK : IsCompact {x | ψ x = 0})
    [IsFiniteMeasure ((Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict
      {x | ψ x = 0})] (hDc : IsCompact (closure {x | o x < 0}))
    (horeg : ∀ x ∈ frontier {x | o x < 0}, fderiv ℝ o x ≠ 0)
    (hKD : {x | ψ x = 0} ⊆ {x | o x < 0})
    (hKL : {x | ψ x = 0} ⊆ closure ({x | o x < 0} ∩ {x | 0 < ψ x}))
    {F : Space → Space} (hF : ∀ x ∈ closure ({x | o x < 0} ∩ {x | 0 < ψ x}), ContDiffAt ℝ 1 F x)
    (htan : ∀ x ∈ frontier {x | o x < 0}, x ∈ closure ({x | o x < 0} ∩ {x | 0 < ψ x}) →
      fderiv ℝ o x (F x) = 0) :
    IntegrableOn (spatialDivergence F) ({x | o x < 0} ∩ {x | 0 < ψ x}) ∧
    IntegrableOn (fun x => inner ℝ (F x) (nrm ψ x)) {x | ψ x = 0}
      (Measure.euclideanHausdorffMeasure 2) ∧
    ∫ x in {x | o x < 0} ∩ {x | 0 < ψ x}, spatialDivergence F x =
      -∫ x in {x | ψ x = 0}, inner ℝ (F x) (nrm ψ x) ∂(Measure.euclideanHausdorffMeasure 2) := by
  have hD : IsOpen {x | o x < 0} := isOpen_lt ho.continuous continuous_const
  have hP : IsOpen {x | 0 < ψ x} := isOpen_lt continuous_const hψ.continuous
  have hL : IsCompact (closure ({x | o x < 0} ∩ {x | 0 < ψ x})) :=
    hDc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  obtain ⟨G, hG, hGc, -, hGF⟩ := exists_extension hL isOpen_univ (subset_univ _) hF
  have hR : MeasurableSet ({x | o x < 0} ∩ {x | 0 < ψ x}) := (hD.inter hP).measurableSet
  have hev := eventually_nhdsSet_iff_forall.1 hGF
  have h1 : EqOn (spatialDivergence G) (spatialDivergence F) ({x | o x < 0} ∩ {x | 0 < ψ x}) :=
    fun x hx => div_congr (hev x (subset_closure hx))
  have h2 : EqOn (fun x => (inner ℝ (G x) (nrm ψ x) : ℝ)) (fun x => inner ℝ (F x) (nrm ψ x))
      {x | ψ x = 0} := fun x hx => by
    simp only [(hev x (hKL hx)).self_of_nhds]
  refine ⟨(div_integrable hG hGc).integrableOn.congr_fun h1 hR,
    IntegrableOn.congr_fun (flux_integrable hψ hG.continuous hGc) h2 hK.isClosed.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun hR h1, ← setIntegral_congr_fun hK.isClosed.measurableSet h2]
  exact outer_global hψ ho hreg hK horeg hKD hG hGc fun x hx h3 => by
    rw [(hev x h3).self_of_nhds, htan x hx h3]

/-! ### Transport of a moving region -/

/-- The matrix of a linear map of physical space. -/
private noncomputable def mat (A : Space →L[ℝ] Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => A (EuclideanSpace.single j 1) i

private theorem det_mat (A : Space →L[ℝ] Space) : A.det = (mat A).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

private theorem contDiff_det : ContDiff ℝ 1 fun A : Space →L[ℝ] Space => A.det := by
  have h : ∀ i j : Fin 3, ContDiff ℝ 1 fun A : Space →L[ℝ] Space =>
      A (EuclideanSpace.single j 1) i := by
    intro i j
    fun_prop
  simp only [det_mat, mat, Matrix.det_fin_three, Matrix.of_apply]
  exact ((((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub (((h 0 2).mul (h 1 1)).mul (h 2 0)))

/-- Jacobi's formula at the identity, for a curve of linear maps of physical space. -/
private theorem hasDerivAt_det {A : ℝ → Space →L[ℝ] Space} {A' : Space →L[ℝ] Space} {t : ℝ}
    (hA : HasDerivAt A A' t) (h1 : A t = ContinuousLinearMap.id ℝ Space) :
    HasDerivAt (fun r => (A r).det) (∑ j, A' (EuclideanSpace.single j 1) j) t := by
  have h : ∀ i j : Fin 3, HasDerivAt (fun r => A r (EuclideanSpace.single j 1) i)
      (A' (EuclideanSpace.single j 1) i) t := fun i j => by
    have h2 := hA.clm_apply (hasDerivAt_const t (EuclideanSpace.single j (1 : ℝ)))
    have h3 := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h2
    exact h3.congr_deriv (by simp)
  simp only [det_mat, mat, Matrix.det_fin_three, Matrix.of_apply]
  have h4 := ((((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub (((h 0 2).mul (h 1 1)).mul (h 2 0)))
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  · simp [h1, Fin.sum_univ_three]
  · simp

/-- **Reynolds transport theorem.** -/
private theorem reynolds {Y Z : ℝ → Space → Space} {Ω : ℝ → Set Space} {f : ℝ → Space → ℝ}
    {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hY : ∀ r ∈ Ioo a b, ∀ x, ContDiffAt ℝ 2 (fun z : ℝ × Space => Y z.1 z.2) (r, x))
    (hZ : ∀ r ∈ Ioo a b, Differentiable ℝ (Z r)) (hZY : ∀ r ∈ Ioo a b, ∀ x, Z r (Y r x) = x)
    (hYt : ∀ x, Y t x = x) (hΩ : ∀ r ∈ Ioo a b, Y r '' Ω t = Ω r) (hΩm : MeasurableSet (Ω t))
    (hL : IsCompact (closure (Ω t)))
    (hf : ∀ r ∈ Ioo a b, ∀ x ∈ closure (Ω r),
      ContDiffAt ℝ 1 (fun z : ℝ × Space => f z.1 z.2) (r, x)) :
    HasDerivAt (fun r => ∫ x in Ω r, f r x)
      (∫ x in Ω t, (deriv (fun r => f r x) t +
        spatialDivergence (fun y => f t y • deriv (fun r => Y r y) t) x)) t := by
  set Φ : ℝ × Space → Space := fun z => Y z.1 z.2 with hΦ
  set A : ℝ × Space → Space →L[ℝ] Space := fun z =>
    (fderiv ℝ Φ z).comp (ContinuousLinearMap.inr ℝ ℝ Space) with hA
  have hslice : ∀ r ∈ Ioo a b, ∀ x, HasFDerivAt (Y r) (A (r, x)) x := fun r hr x => by
    have h1 := ((hY r hr x).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp x (hasFDerivAt_prodMk_right r x)
  have htime : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun r => Y r x) (fderiv ℝ Φ (r, x) (1, 0)) r :=
    fun r hr x => by
      have h1 := ((hY r hr x).differentiableAt (by simp)).hasFDerivAt
      exact h1.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
  have hAsm : ∀ r ∈ Ioo a b, ∀ x, ContDiffAt ℝ 1 A (r, x) := fun r hr x =>
    ((hY r hr x).fderiv_right (by norm_num)).clm_comp contDiffAt_const
  have hdet0 : ∀ r ∈ Ioo a b, ∀ x, (A (r, x)).det ≠ 0 := fun r hr x => by
    have h1 : HasFDerivAt (fun y => Z r (Y r y)) ((fderiv ℝ (Z r) (Y r x)).comp (A (r, x))) x :=
      (hZ r hr (Y r x)).hasFDerivAt.comp x (hslice r hr x)
    have h2 : HasFDerivAt (fun y => Z r (Y r y)) (ContinuousLinearMap.id ℝ Space) x := by
      simp only [hZY r hr]
      exact hasFDerivAt_id x
    have h3 := h1.unique h2
    have h4 : (fderiv ℝ (Z r) (Y r x)).det * (A (r, x)).det = 1 := by
      have h5 := congrArg ContinuousLinearMap.det h3
      simpa [ContinuousLinearMap.det, LinearMap.det_comp] using h5
    exact right_ne_zero_of_mul_eq_one h4
  have hcl : ∀ r ∈ Ioo a b, ∀ x ∈ closure (Ω t), Y r x ∈ closure (Ω r) := fun r hr x hx => by
    rw [← hΩ r hr]
    have hc : Continuous (Y r) :=
      continuous_iff_continuousAt.2 fun x => (hslice r hr x).continuousAt
    exact image_closure_subset_closure_image hc ⟨x, hx, rfl⟩
  let H : ℝ × Space → ℝ := fun z => |(A z).det| * f z.1 (Y z.1 z.2)
  have hH : ∀ r ∈ Ioo a b, ∀ x ∈ closure (Ω t), ContDiffAt ℝ 1 H (r, x) := fun r hr x hx => by
    have h1 : ContDiffAt ℝ 1 (fun z : ℝ × Space => |(A z).det|) (r, x) :=
      (contDiff_det.contDiffAt.comp (r, x) (hAsm r hr x)).abs (hdet0 r hr x)
    have h2 : ContDiffAt ℝ 1 (fun z : ℝ × Space => (z.1, Φ z)) (r, x) :=
      contDiffAt_fst.prodMk ((hY r hr x).of_le (by norm_num))
    have h3 := ContDiffAt.comp (r, x) (g := fun z : ℝ × Space => f z.1 z.2)
      (f := fun z : ℝ × Space => (z.1, Φ z)) (hf r hr _ (hcl r hr x hx)) h2
    exact h1.mul h3
  have hcov : ∀ r ∈ Ioo a b, ∫ x in Ω r, f r x = ∫ x in Ω t, H (r, x) := fun r hr => by
    have hinj : InjOn (Y r) (Ω t) := fun x _ y _ hxy => by
      rw [← hZY r hr x, ← hZY r hr y, hxy]
    rw [← hΩ r hr, integral_image_eq_integral_abs_det_fderiv_smul volume hΩm
      (fun x _ => (hslice r hr x).hasFDerivWithinAt) hinj]
    rfl
  have hHt : ∀ r ∈ Ioo a b, ∀ x ∈ closure (Ω t),
      HasDerivAt (fun r => H (r, x)) (fderiv ℝ H (r, x) (1, 0)) r := fun r hr x hx => by
    have h1 := ((hH r hr x hx).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
  -- a compact time interval around `t`
  obtain ⟨η, hη, hηI⟩ : ∃ η > 0, Icc (t - η) (t + η) ⊆ Ioo a b := by
    obtain ⟨η, hη, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ioo_mem_nhds ht.1 ht.2)
    exact ⟨η, hη, by rwa [← Real.closedBall_eq_Icc]⟩
  have hcont : ∀ r ∈ Ioo a b, ContinuousOn (fun x => H (r, x)) (closure (Ω t)) := fun r hr x hx =>
    ((hH r hr x hx).continuousAt.comp (f := fun x => (r, x)) (by fun_prop)).continuousWithinAt
  have hcont' : ContinuousOn (fun z => fderiv ℝ H z (1, 0))
      (Icc (t - η) (t + η) ×ˢ closure (Ω t)) := fun z hz => by
    have h1 := ((hH z.1 (hηI hz.1) z.2 hz.2).fderiv_right (m := 0) (by simp)).continuousAt
    exact (h1.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hL).exists_bound_of_continuousOn hcont'
  have hint : ∀ {g : Space → ℝ}, ContinuousOn g (closure (Ω t)) → IntegrableOn g (Ω t) :=
    fun hg => (hg.integrableOn_compact hL).mono_set subset_closure
  have hfin : IsFiniteMeasure (volume.restrict (Ω t)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hL.measure_lt_top⟩
  have hηt : t ∈ Icc (t - η) (t + η) := ⟨by linarith, by linarith⟩
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ω t))
    (F := fun r x => H (r, x)) (F' := fun r x => fderiv ℝ H (r, x) (1, 0)) (x₀ := t)
    (s := Icc (t - η) (t + η)) (bound := fun _ => C) (Icc_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact (hint (hcont r hr)).aestronglyMeasurable)
    (hint (hcont t ht))
    (hint (hcont'.comp (f := fun x => (t, x)) (by fun_prop) fun x hx =>
      ⟨hηt, hx⟩)).aestronglyMeasurable
    ((ae_restrict_mem hΩm).mono fun x hx r hr => hC (r, x) ⟨hr, subset_closure hx⟩)
    (integrable_const C)
    ((ae_restrict_mem hΩm).mono fun x hx r hr => hHt r (hηI hr) x (subset_closure hx))).2
  have hEq : (fun r => ∫ x in Ω r, f r x) =ᶠ[𝓝 t] fun r => ∫ x in Ω t, H (r, x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact hcov r hr
  refine (hmain.congr_of_eventuallyEq hEq).congr_deriv ?_
  refine setIntegral_congr_fun hΩm fun x hx => ?_
  -- the pointwise derivative at time `t`
  have hx' := subset_closure hx
  have hft := (hf t ht x hx').differentiableAt (by simp)
  have hAt : A (t, x) = ContinuousLinearMap.id ℝ Space := by
    refine (hslice t ht x).unique ?_
    rw [show Y t = id from funext hYt]
    exact hasFDerivAt_id x
  have hD2 := ((hY t ht x).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hAd : HasDerivAt (fun r => A (r, x)) ((fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0)).comp
      (ContinuousLinearMap.inr ℝ ℝ Space)) t := by
    have h1 : HasDerivAt (fun r => fderiv ℝ Φ (r, x)) (fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0)) t :=
      hD2.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have h2 := h1.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ Space))
    simpa using h2
  have hsymm := (hY t ht x).isSymmSndFDerivAt (by simp)
  have hw : HasFDerivAt (fun y => deriv (fun r => Y r y) t)
      ((ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))).comp
        ((fderiv ℝ (fderiv ℝ Φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Space))) x := by
    have h1 : (fun y => deriv (fun r => Y r y) t) = fun y => fderiv ℝ Φ (t, y) (1, 0) :=
      funext fun y => (htime t ht y).deriv
    rw [h1]
    exact (ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))).hasFDerivAt.comp x
      (hD2.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  have hdetd : HasDerivAt (fun r => |(A (r, x)).det|)
      (spatialDivergence (fun y => deriv (fun r => Y r y) t) x) t := by
    have h1 := hasDerivAt_det hAd hAt
    have h2 : ∀ᶠ r in 𝓝 t, 0 < (A (r, x)).det := by
      refine h1.continuousAt.eventually (lt_mem_nhds ?_)
      change 0 < (A (t, x)).det
      rw [hAt]
      simp [ContinuousLinearMap.det]
    refine (h1.congr_of_eventuallyEq (h2.mono fun r hr => abs_of_pos hr)).congr_deriv ?_
    rw [spatialDivergence, hw.fderiv]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 := hsymm.eq (1, 0) (0, EuclideanSpace.single j 1)
    simp [h3]
  have hfd : HasDerivAt (fun r => f r (Y r x)) (deriv (fun r => f r x) t +
      fderiv ℝ (f t) x (deriv (fun r => Y r x) t)) t := by
    have h0 : ((t, Y t x) : ℝ × Space) = (t, x) := by rw [hYt]
    have h1 : HasDerivAt (fun r => ((r, Y r x) : ℝ × Space)) (1, deriv (fun r => Y r x) t) t :=
      (hasDerivAt_id t).prodMk ((htime t ht x).differentiableAt.hasDerivAt)
    have h2 := hft.hasFDerivAt
    have h3 : HasFDerivAt (fun z : ℝ × Space => f z.1 z.2)
      (fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, x)) (t, Y t x) := by rw [h0]; exact h2
    have h4 := h3.comp_hasDerivAt t h1
    have h7 := h2.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have h5 : deriv (fun r => f r x) t = fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, x) (1, 0) :=
      h7.deriv
    have h6 : fderiv ℝ (f t) x = (fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ Space) := (h2.comp x (hasFDerivAt_prodMk_right t x)).fderiv
    refine h4.congr_deriv ?_
    rw [h5, h6, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add]
    simp
  have h1 := (hHt t ht x hx').unique (hdetd.mul hfd)
  have hfs : DifferentiableAt ℝ (f t) x :=
    hft.comp x (f := fun y => (t, y)) (by fun_prop)
  rw [h1, div_smul hfs hw.differentiableAt, hAt, hYt]
  simp [ContinuousLinearMap.det]
  ring

/-! ### Regularity of the fields and the interior energy identity -/

private theorem contDiffAt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Space → E} {t : ℝ} {x : Space} {n : WithTop ℕ∞}
    (h : ContDiffAt ℝ n (fun z : ℝ × Space => f z.1 z.2) (t, x)) : ContDiffAt ℝ n (f t) x :=
  h.comp x (contDiffAt_const.prodMk contDiffAt_id)

private theorem contDiffAt_gradient {f : Space → ℝ} {x : Space} (h : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (gradient f) x :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (h.fderiv_right (by norm_num))

/-- The transposed velocity gradient applied to the velocity. -/
private noncomputable def workField (u : Space → Space) (y : Space) : Space :=
  ∑ j : Fin 3, (inner ℝ (fderiv ℝ u y (EuclideanSpace.single j 1)) (u y) : ℝ) •
    EuclideanSpace.single j (1 : ℝ)

private theorem workField_at {u : Space → Space} {x : Space} (h : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (workField u) x := by
  refine ContDiffAt.sum fun j _ => ?_
  exact (((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).inner ℝ
    (h.of_le (by norm_num))).smul contDiffAt_const

private theorem inner_workField (u : Space → Space) (y v : Space) :
    inner ℝ (workField u y) v = inner ℝ (fderiv ℝ u y v) (u y) := by
  conv_rhs => rw [← sum_smul_single v]
  rw [workField, sum_inner, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp
  ring

private theorem div_smul_const {h : Space → ℝ} {x : Space} (hh : DifferentiableAt ℝ h x)
    (v : Space) : spatialDivergence (fun y => h y • v) x = fderiv ℝ h x v := by
  rw [div_smul hh (by fun_prop)]
  simp [spatialDivergence]

private theorem div_const_smul (c : ℝ) {F : Space → Space} {x : Space}
    (hF : DifferentiableAt ℝ F x) :
    spatialDivergence (fun y => c • F y) x = c * spatialDivergence F x := by
  rw [div_smul (h := fun _ => c) (by fun_prop) hF]
  simp

private theorem div_workField {u : Space → Space} {x : Space} (h : ContDiffAt ℝ 2 u x) :
    spatialDivergence (workField u) x =
      inner ℝ (Laplacian.laplacian u x) (u x) + velocityGradientSq u x := by
  have hu := (h.differentiableAt (by simp)).hasFDerivAt
  have hu' := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hj : ∀ j : Fin 3, HasFDerivAt
      (fun y => (inner ℝ (fderiv ℝ u y (EuclideanSpace.single j 1)) (u y) : ℝ)) _ x := fun j =>
    (hu'.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)).inner ℝ hu
  unfold workField
  rw [div_sum _ fun j _ => (hj j).differentiableAt.smul_const _]
  simp only [div_smul_const (hj _).differentiableAt, (hj _).fderiv]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ), velocityGradientSq, sum_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply, ← real_inner_self_eq_norm_sq]
  simp
  ring

private theorem contDiffAt_combination {F₁ F₂ F₃ F₄ : Space → Space} {x : Space}
    (h₁ : ContDiffAt ℝ 1 F₁ x) (h₂ : ContDiffAt ℝ 1 F₂ x) (h₃ : ContDiffAt ℝ 1 F₃ x)
    (h₄ : ContDiffAt ℝ 1 F₄ x) (c : ℝ) :
    ContDiffAt ℝ 1 (fun y => F₁ y + F₂ y + c • F₃ y - F₄ y) x := by
  have h₃' : ContDiffAt ℝ 1 (fun y => c • F₃ y) x := h₃.const_smul c
  fun_prop

private theorem div_combination {F₁ F₂ F₃ F₄ : Space → Space} {x : Space}
    (h₁ : DifferentiableAt ℝ F₁ x) (h₂ : DifferentiableAt ℝ F₂ x) (h₃ : DifferentiableAt ℝ F₃ x)
    (h₄ : DifferentiableAt ℝ F₄ x) (c : ℝ) :
    spatialDivergence (fun y => F₁ y + F₂ y + c • F₃ y - F₄ y) x =
      spatialDivergence F₁ x + spatialDivergence F₂ x + c * spatialDivergence F₃ x -
        spatialDivergence F₄ x := by
  have h₃' : DifferentiableAt ℝ (fun y => c • F₃ y) x := h₃.fun_const_smul c
  rw [div_sub ((h₁.fun_add h₂).fun_add h₃') h₄, div_add (h₁.fun_add h₂) h₃', div_add h₁ h₂,
    div_const_smul c h₃]

section Balance

variable {g : Geometry} {N : ℕ} {m : Model g N} {a b : ℝ}

private theorem entropy_at (hf : SmoothFields m a b) {s : Fin 2} {t : ℝ} (ht : t ∈ Icc a b)
    {x : Space} (hx : x ∈ closure (g.region s t)) :
    ContDiffAt ℝ ⊤ m.entropy (m.concentration s t x) :=
  hf.entropy_smooth.contDiffAt
    (hf.concentrationDomain_open.mem_nhds (hf.concentration_admissible s t ht x hx).1)

private theorem entropy_comp_at (hf : SmoothFields m a b) {s : Fin 2} {t : ℝ} (ht : t ∈ Icc a b)
    {x : Space} (hx : x ∈ closure (g.region s t)) :
    ContDiffAt ℝ ⊤ (fun z : ℝ × Space => m.entropy (m.concentration s z.1 z.2)) (t, x) :=
  ContDiffAt.comp (t, x) (g := m.entropy) (entropy_at hf ht hx)
    (hf.concentration_smooth s t ht x hx)

private theorem potential_at (hf : SmoothFields m a b) {s : Fin 2} {t : ℝ} (ht : t ∈ Icc a b)
    {x : Space} (hx : x ∈ closure (g.region s t)) (k : Fin N) :
    ContDiffAt ℝ 2 (fun y => m.chemicalPotential s t y k) x := by
  have h1 : ContDiffAt ℝ 2 (fun c => fderiv ℝ m.entropy c (Pi.single k 1))
      (m.concentration s t x) :=
    ((entropy_at hf ht hx).fderiv_right (m := 2) le_top).clm_apply contDiffAt_const
  exact h1.comp x ((contDiffAt_slice (hf.concentration_smooth s t ht x hx)).of_le le_top)

/-- The mobility `cₖ Dₖ / (k_B T)` of solute `k`. -/
private noncomputable def mobility (m : Model g N) (s : Fin 2) (t : ℝ) (k : Fin N) (y : Space) :
    ℝ := m.concentration s t y k * m.diffusion s k / m.thermalEnergy

/-- The energy flux, relative to the moving membrane. -/
private noncomputable def energyFlux (m : Model g N) (s : Fin 2) (t : ℝ) (y : Space) : Space :=
  m.entropy (m.concentration s t y) • (g.membraneVelocity t y - m.velocity s t y) +
    (∑ k, m.chemicalPotential s t y k •
      (mobility m s t k y • gradient (fun z => m.chemicalPotential s t z k) y)) +
    m.viscosity • workField (m.velocity s t) y - m.pressure s t y • m.velocity s t y

private theorem fderiv_eq_sum_potential (m : Model g N) (s : Fin 2) (t : ℝ) (x : Space)
    (v : Fin N → ℝ) :
    fderiv ℝ m.entropy (m.concentration s t x) v = ∑ k, v k * m.chemicalPotential s t x k := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : Pi.single k (v k) = v k • (Pi.single k (1 : ℝ) : Fin N → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h1, map_smul, smul_eq_mul]
  rfl

private theorem conc_at (hf : SmoothFields m a b) {s : Fin 2} {t : ℝ} (ht : t ∈ Icc a b)
    {x : Space} (hx : x ∈ closure (g.region s t)) (k : Fin N) :
    ContDiffAt ℝ 2 (fun y => m.concentration s t y k) x :=
  contDiffAt_pi.1 ((contDiffAt_slice (hf.concentration_smooth s t ht x hx)).of_le le_top) k

private theorem mobility_at (hf : SmoothFields m a b) {s : Fin 2} {t : ℝ} (ht : t ∈ Icc a b)
    {x : Space} (hx : x ∈ closure (g.region s t)) (k : Fin N) :
    ContDiffAt ℝ 2 (mobility m s t k) x :=
  ((conc_at hf ht hx k).mul contDiffAt_const).div_const _

private theorem energyFlux_at (hf : SmoothFields m a b) {s : Fin 2} {t : ℝ} (ht : t ∈ Icc a b)
    {x : Space} (hx : x ∈ closure (g.region s t)) (hw : ContDiffAt ℝ 1 (g.membraneVelocity t) x) :
    ContDiffAt ℝ 1 (energyFlux m s t) x := by
  have h1 := (contDiffAt_slice (f := fun t y => m.entropy (m.concentration s t y))
    (entropy_comp_at hf ht hx)).of_le (m := 1) le_top
  have h2 := (contDiffAt_slice (hf.velocity_smooth s t ht x hx)).of_le (m := 2) le_top
  have h3 := (contDiffAt_slice (hf.pressure_smooth s t ht x hx)).of_le (m := 1) le_top
  have h4 := h2.of_le (m := 1) (by norm_num)
  have h5 : ContDiffAt ℝ 1 (fun y => ∑ k, m.chemicalPotential s t y k •
      (mobility m s t k y • gradient (fun z => m.chemicalPotential s t z k) y)) x :=
    ContDiffAt.sum fun k _ => ((potential_at hf ht hx k).of_le (by norm_num)).smul
      (((mobility_at hf ht hx k).of_le (by norm_num)).smul
        (contDiffAt_gradient (potential_at hf ht hx k)))
  exact contDiffAt_combination (h1.smul (hw.sub h4)) h5 (workField_at h2) (h3.smul h4) _

/-- In the fluid, the transported entropy changes by the divergence of the energy flux minus the
bulk dissipation. -/
private theorem interior_identity (hf : SmoothFields m a b) (he : MembraneEquations m a b)
    {s : Fin 2} {t : ℝ} (ht : t ∈ Ioo a b) {x : Space} (hx : x ∈ g.region s t)
    (hw : ContDiffAt ℝ 1 (g.membraneVelocity t) x) :
    deriv (fun r => m.entropy (m.concentration s r x)) t +
        spatialDivergence (fun y => m.entropy (m.concentration s t y) • g.membraneVelocity t y) x =
      spatialDivergence (energyFlux m s t) x - m.bulkDissipationDensity s t x := by
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hx' := subset_closure hx
  have hent := entropy_at hf ht' hx'
  have hS : DifferentiableAt ℝ (fun y => m.entropy (m.concentration s t y)) x :=
    ((contDiffAt_slice (f := fun t y => m.entropy (m.concentration s t y))
      (entropy_comp_at hf ht' hx')).of_le (m := 1) le_top).differentiableAt (by simp)
  have hu2 := (contDiffAt_slice (hf.velocity_smooth s t ht' x hx')).of_le (m := 2) le_top
  have hu : DifferentiableAt ℝ (m.velocity s t) x := hu2.differentiableAt (by simp)
  have hp : DifferentiableAt ℝ (m.pressure s t) x :=
    ((contDiffAt_slice (hf.pressure_smooth s t ht' x hx')).of_le (m := 1) le_top).differentiableAt
      (by simp)
  have hwd := hw.differentiableAt (by simp)
  have hμ : ∀ k, DifferentiableAt ℝ (fun y => m.chemicalPotential s t y k) x := fun k =>
    (potential_at hf ht' hx' k).differentiableAt (by simp)
  have hMg : ∀ k, DifferentiableAt ℝ (fun y => mobility m s t k y •
      gradient (fun z => m.chemicalPotential s t z k) y) x := fun k =>
    ((mobility_at hf ht' hx' k).differentiableAt (by simp)).smul
      ((contDiffAt_gradient (potential_at hf ht' hx' k)).differentiableAt (by simp))
  have hc : ∀ k, DifferentiableAt ℝ (fun y => m.concentration s t y k) x := fun k =>
    (conc_at hf ht' hx' k).differentiableAt (by simp)
  have hdiv0 := he.incompressible t ht s x hx
  -- time derivative
  have hct : DifferentiableAt ℝ (fun r => m.concentration s r x) t := by
    have h1 := ((hf.concentration_smooth s t ht' x hx').of_le (m := 1) le_top).differentiableAt
      (by simp)
    exact h1.comp t (f := fun r => (r, x)) (by fun_prop)
  have htime : deriv (fun r => m.entropy (m.concentration s r x)) t =
      ∑ k, deriv (fun r => m.concentration s r x k) t * m.chemicalPotential s t x k := by
    have h1 := ((hent.of_le (m := 1) le_top).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t hct.hasDerivAt
    have h2 : deriv (fun r => m.entropy (m.concentration s r x)) t = _ := h1.deriv
    rw [h2, fderiv_eq_sum_potential]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deriv_pi fun k => (hasDerivAt_pi.1 hct.hasDerivAt k).differentiableAt]
  have hspace : ∀ v, fderiv ℝ (fun y => m.entropy (m.concentration s t y)) x v =
      ∑ k, fderiv ℝ (fun y => m.concentration s t y k) x v * m.chemicalPotential s t x k := by
    intro v
    have hcs : HasFDerivAt (m.concentration s t)
        (ContinuousLinearMap.pi fun k => fderiv ℝ (fun y => m.concentration s t y k) x) x :=
      hasFDerivAt_pi.2 fun k => (hc k).hasFDerivAt
    have h1 := ((hent.of_le (m := 1) le_top).differentiableAt (by simp)).hasFDerivAt.comp x hcs
    have h2 : fderiv ℝ (fun y => m.entropy (m.concentration s t y)) x = _ := h1.fderiv
    rw [h2, ContinuousLinearMap.comp_apply, fderiv_eq_sum_potential]
    rfl
  -- divergence of the energy flux
  have hgrad : ∀ k, fderiv ℝ (fun y => m.chemicalPotential s t y k) x
      (gradient (fun z => m.chemicalPotential s t z k) x) =
        ‖gradient (fun z => m.chemicalPotential s t z k) x‖ ^ 2 := fun k => by
    rw [← real_inner_self_eq_norm_sq, gradient, InnerProductSpace.toDual_symm_apply]
  have hk : ∀ k, spatialDivergence (fun y => m.chemicalPotential s t y k •
      (mobility m s t k y • gradient (fun z => m.chemicalPotential s t z k) y)) x =
      mobility m s t k x * ‖gradient (fun z => m.chemicalPotential s t z k) x‖ ^ 2 +
        m.chemicalPotential s t x k * (deriv (fun r => m.concentration s r x k) t +
          fderiv ℝ (fun y => m.concentration s t y k) x (m.velocity s t x)) := fun k => by
    have h1 := he.advection_diffusion t ht s x hx k
    rw [div_smul (hc k) hu, hdiv0, mul_zero, add_zero] at h1
    rw [div_smul (hμ k) (hMg k), map_smul, smul_eq_mul, hgrad, h1]
    rfl
  have hW := ((workField_at hu2).differentiableAt (by simp))
  have hstokes : m.viscosity * inner ℝ (Laplacian.laplacian (m.velocity s t) x) (m.velocity s t x) =
      fderiv ℝ (m.pressure s t) x (m.velocity s t x) := by
    have h1 := congrArg (fun v => (inner ℝ v (m.velocity s t x) : ℝ)) (he.stokes t ht s x hx)
    simp only [inner_sub_left, real_inner_smul_left, inner_zero_left] at h1
    rw [gradient, InnerProductSpace.toDual_symm_apply] at h1
    linarith
  have hd1 : DifferentiableAt ℝ (fun y => m.entropy (m.concentration s t y) •
      (g.membraneVelocity t y - m.velocity s t y)) x := hS.smul (hwd.sub hu)
  have hd2 : DifferentiableAt ℝ (fun y => ∑ k, m.chemicalPotential s t y k •
      (mobility m s t k y • gradient (fun z => m.chemicalPotential s t z k) y)) x :=
    DifferentiableAt.fun_sum fun k _ => (hμ k).smul (hMg k)
  have hflux : spatialDivergence (energyFlux m s t) x =
      spatialDivergence (fun y => m.entropy (m.concentration s t y) •
        (g.membraneVelocity t y - m.velocity s t y)) x +
      (∑ k, spatialDivergence (fun y => m.chemicalPotential s t y k •
        (mobility m s t k y • gradient (fun z => m.chemicalPotential s t z k) y)) x) +
      m.viscosity * spatialDivergence (workField (m.velocity s t)) x -
      spatialDivergence (fun y => m.pressure s t y • m.velocity s t y) x := by
    have h1 : spatialDivergence (fun y => ∑ k, m.chemicalPotential s t y k •
        (mobility m s t k y • gradient (fun z => m.chemicalPotential s t z k) y)) x =
        ∑ k, spatialDivergence (fun y => m.chemicalPotential s t y k •
          (mobility m s t k y • gradient (fun z => m.chemicalPotential s t z k) y)) x :=
      div_sum _ fun k _ => (hμ k).fun_smul (hMg k)
    rw [← h1]
    exact div_combination hd1 hd2 hW (hp.fun_smul hu) _
  rw [hflux, div_smul hS (hwd.fun_sub hu), div_sub hwd hu, div_smul hp hu, div_workField hu2,
    div_smul hS hwd, hdiv0, map_sub, hspace (m.velocity s t x), htime]
  simp only [hk, Finset.sum_add_distrib, mul_add, Model.bulkDissipationDensity]
  rw [hstokes]
  have h1 : ∀ k, mobility m s t k x =
    m.concentration s t x k * m.diffusion s k / m.thermalEnergy := fun k => rfl
  simp only [h1]
  have h2 : ∑ k, m.chemicalPotential s t x k * deriv (fun r => m.concentration s r x k) t =
      ∑ k, deriv (fun r => m.concentration s r x k) t * m.chemicalPotential s t x k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h3 : ∑ k, m.chemicalPotential s t x k *
      fderiv ℝ (fun y => m.concentration s t y k) x (m.velocity s t x) =
      ∑ k, fderiv ℝ (fun y => m.concentration s t y k) x (m.velocity s t x) *
        m.chemicalPotential s t x k := Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h2, h3]
  ring

/-! ### The energy flux through the membrane -/

/-- Two fields that agree on a regular level set and have the same divergence there have the same
normal component of every directional derivative. -/
private theorem inner_gradient_jump {ψ : Space → ℝ} {u v : Space → Space} {x : Space}
    (hψ : ContDiffAt ℝ 1 ψ x) (hreg : fderiv ℝ ψ x ≠ 0) (hx : ψ x = 0)
    (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x) (heq : ∀ y, ψ y = 0 → u y = v y)
    (hdiv : spatialDivergence u x = spatialDivergence v x) (z : Space) :
    inner ℝ (gradient ψ x) (fderiv ℝ u x z) = inner ℝ (gradient ψ x) (fderiv ℝ v x z) := by
  have hc : ∀ i : Fin 3, ∃ c : ℝ, ∀ z,
      fderiv ℝ u x z i - fderiv ℝ v x z i = c * fderiv ℝ ψ x z := by
    intro i
    have hd := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasStrictFDerivAt.comp x
      ((hu.hasStrictFDerivAt_fderiv one_ne_zero).sub (hv.hasStrictFDerivAt_fderiv one_ne_zero))
    have hext : IsLocalExtrOn (⇑(EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘ (u - v))
        {y | ψ y = ψ x} x := by
      left
      filter_upwards [self_mem_nhdsWithin] with y hy
      have h1 : ψ y = 0 := Eq.trans hy hx
      simp [heq y h1, heq x hx]
    obtain ⟨p, q, hpq, h⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d
      (hψ.hasStrictFDerivAt_fderiv one_ne_zero) hd
    have hq : q ≠ 0 := by
      rintro rfl
      have hp : p ≠ 0 := fun hp => hpq (by simp [hp])
      rw [zero_smul, add_zero] at h
      exact hreg ((smul_eq_zero.1 h).resolve_left hp)
    refine ⟨-p / q, fun z => ?_⟩
    have h2 := DFunLike.congr_fun h z
    have h3 : p * fderiv ℝ ψ x z + q * (fderiv ℝ u x z i - fderiv ℝ v x z i) = 0 := by
      simpa using h2
    field_simp
    linarith
  choose c hc using hc
  have h1 : ∀ i, gradient ψ x i = fderiv ℝ ψ x (EuclideanSpace.single i 1) := fun i => by
    rw [gradient, ← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]
    simp
  have htr : ∑ i, c i * gradient ψ x i = 0 := by
    simp only [h1, ← hc]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.2 hdiv
  rw [← sub_eq_zero, ← inner_sub_right, PiLp.inner_apply]
  have h2 : ∀ i, inner ℝ (gradient ψ x i) ((fderiv ℝ u x z - fderiv ℝ v x z) i) =
      fderiv ℝ ψ x z * (c i * gradient ψ x i) := fun i => by
    rw [PiLp.sub_apply, hc]
    simp
    ring
  simp only [h2]
  rw [← Finset.mul_sum, htr, mul_zero]

/-- The energy flux out of one side of the membrane. -/
private theorem side_flux (he : MembraneEquations m a b) {t : ℝ} (ht : t ∈ Ioo a b) {x : Space}
    (hx : x ∈ g.membrane t) (hn : ‖g.normal t x‖ = 1) (s : Fin 2) :
    inner ℝ (energyFlux m s t x) (g.normal t x) =
      -(m.waterFlux t x * m.entropicWaterPotential s t x) -
        ∑ k, m.chemicalPotential s t x k *
          (m.passiveSoluteFlux t x k + m.activeSoluteFlux t x k) +
        (inner ℝ (m.stress s t x (g.normal t x)) (m.velocity s t x) -
          m.viscosity * inner ℝ (g.normal t x)
            (fderiv ℝ (m.velocity s t) x (m.velocity s t x))) := by
  set n := g.normal t x with hndef
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hslip := he.osmotic_slip t ht x hx s
  have hw : g.membraneVelocity t x - m.velocity s t x = -(m.waterFlux t x • n) := by
    rw [← hslip, neg_sub]
  have hun : inner ℝ (m.velocity s t x) n =
      inner ℝ (g.membraneVelocity t x) n + m.waterFlux t x := by
    have h1 : m.velocity s t x = g.membraneVelocity t x + m.waterFlux t x • n := by
      rw [← hslip]; abel
    rw [h1, inner_add_left, real_inner_smul_left, hnn, mul_one]
  have hk : ∀ k, mobility m s t k x *
      inner ℝ (gradient (fun z => m.chemicalPotential s t z k) x) n =
      m.concentration s t x k * m.waterFlux t x -
        (m.passiveSoluteFlux t x k + m.activeSoluteFlux t x k) := fun k => by
    have h1 := he.solute_conservation t ht x hx s k
    rw [Model.soluteFlux, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hndef,
      hun] at h1
    rw [mobility]
    linarith
  have hstress : inner ℝ (m.stress s t x n) (m.velocity s t x) =
      m.viscosity * (inner ℝ (fderiv ℝ (m.velocity s t) x n) (m.velocity s t x) +
        inner ℝ n (fderiv ℝ (m.velocity s t) x (m.velocity s t x))) -
        m.pressure s t x * inner ℝ (m.velocity s t x) n := by
    simp only [Model.stress, _root_.sub_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.id_apply, inner_sub_left, real_inner_smul_left, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm n (m.velocity s t x)]
  rw [hstress, energyFlux, hw]
  simp only [inner_sub_left, inner_add_left, sum_inner, real_inner_smul_left, inner_neg_left,
    inner_workField, hk, hnn, smul_neg]
  rw [Model.entropicWaterPotential]
  have h1 : ∑ k, m.chemicalPotential s t x k * (m.concentration s t x k * m.waterFlux t x -
      (m.passiveSoluteFlux t x k + m.activeSoluteFlux t x k)) =
      m.waterFlux t x * ∑ k, m.concentration s t x k * m.chemicalPotential s t x k -
        ∑ k, m.chemicalPotential s t x k *
          (m.passiveSoluteFlux t x k + m.activeSoluteFlux t x k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  ring

/-- The jump of the energy flux is the elastic power minus the dissipation and the pump power. -/
private theorem flux_jump (he : MembraneEquations m a b) {t : ℝ} (ht : t ∈ Ioo a b) {x : Space}
    (hx : x ∈ g.membrane t) (hn : ‖g.normal t x‖ = 1)
    (hjump : ∀ z, inner ℝ (g.normal t x) (fderiv ℝ (m.velocity 0 t) x z) =
      inner ℝ (g.normal t x) (fderiv ℝ (m.velocity 1 t) x z)) :
    inner ℝ (energyFlux m 0 t x) (g.normal t x) - inner ℝ (energyFlux m 1 t x) (g.normal t x) =
      inner ℝ (m.elasticForce t x) (g.membraneVelocity t x) - m.passiveDissipationDensity t x -
        m.activePowerDensity t x := by
  have hv : ∀ s, m.velocity s t x =
      g.membraneVelocity t x + m.waterFlux t x • g.normal t x := fun s => by
    rw [← he.osmotic_slip t ht x hx s]; abel
  have hF := he.force_balance t ht x hx
  simp only [jump] at hF
  rw [side_flux he ht hx hn, side_flux he ht hx hn, hjump, hv 0, hv 1, ← hF]
  simp only [Model.passiveDissipationDensity, Model.activePowerDensity, Model.waterPotential, jump,
    inner_add_right, inner_sub_left, real_inner_smul_right, mul_add, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    real_inner_comm (g.normal t x) (m.stress 0 t x (g.normal t x)),
    real_inner_comm (g.normal t x) (m.stress 1 t x (g.normal t x))]
  ring

/-! ### The geometry at a fixed time -/

private theorem fderiv_ne_zero_of_gradient {ψ : Space → ℝ} {x : Space} (h : gradient ψ x ≠ 0) :
    fderiv ℝ ψ x ≠ 0 := fun h0 => h (by rw [gradient, h0, map_zero])

private theorem region_zero (g : Geometry) (t : ℝ) :
    g.region 0 t = g.domain ∩ {x | g.membraneLevel t x < 0} := by
  simp [Geometry.region]

private theorem region_one (g : Geometry) (t : ℝ) :
    g.region 1 t = g.domain ∩ {x | 0 < g.membraneLevel t x} := by
  simp [Geometry.region]

private theorem level_contDiff (hg : SmoothGeometry g a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ContDiff ℝ 2 (g.membraneLevel t) :=
  contDiff_iff_contDiffAt.2 fun x => (contDiffAt_slice (hg.level_smooth t ht x)).of_le le_top

private theorem domain_isOpen (hg : SmoothGeometry g a b) : IsOpen g.domain :=
  isOpen_lt hg.outer_smooth.continuous continuous_const

private theorem region_isOpen (hg : SmoothGeometry g a b) {t : ℝ} (ht : t ∈ Icc a b) (s : Fin 2) :
    IsOpen (g.region s t) := by
  have h1 := (level_contDiff hg ht).continuous
  fin_cases s
  · change IsOpen (g.region 0 t)
    rw [region_zero]
    exact (domain_isOpen hg).inter (isOpen_lt h1 continuous_const)
  · change IsOpen (g.region 1 t)
    rw [region_one]
    exact (domain_isOpen hg).inter (isOpen_lt continuous_const h1)

private theorem region_compact (hg : SmoothGeometry g a b) (s : Fin 2) (t : ℝ) :
    IsCompact (closure (g.region s t)) :=
  hg.bounded.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)

private theorem membrane_subset_closure (hg : SmoothGeometry g a b) {t : ℝ} (ht : t ∈ Icc a b)
    (s : Fin 2) : g.membrane t ⊆ closure (g.region s t) := by
  fin_cases s
  · change g.membrane t ⊆ closure (g.region 0 t)
    rw [← hg.interior_boundary t ht]
    exact frontier_subset_closure
  · change g.membrane t ⊆ closure (g.region 1 t)
    refine subset_trans ?_ frontier_subset_closure
    rw [hg.exterior_boundary t ht]
    exact subset_union_left

private theorem membrane_subset_domain (hg : SmoothGeometry g a b) {t : ℝ} (ht : t ∈ Icc a b) :
    g.membrane t ⊆ g.domain :=
  (membrane_subset_closure hg ht 0).trans (hg.interior_containment t ht)

private theorem normal_norm (hg : SmoothGeometry g a b) {t : ℝ} (ht : t ∈ Icc a b) {x : Space}
    (hx : x ∈ g.membrane t) : ‖g.normal t x‖ = 1 := by
  rw [Geometry.normal, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (hg.membrane_regular t ht x hx))]

/-- The motion between the configurations at times `t` and `r`. -/
private noncomputable def motion (g : Geometry) (t r : ℝ) (x : Space) : Space :=
  g.position r ((g.position t).symm x)

private theorem motion_at (hg : SmoothGeometry g a b) {t r : ℝ} (ht : t ∈ Icc a b)
    (hr : r ∈ Icc a b) (x : Space) :
    ContDiffAt ℝ 2 (fun z : ℝ × Space => motion g t z.1 z.2) (r, x) := by
  have h1 : ContDiffAt ℝ 2 (fun y => (g.position t).symm y) x :=
    (contDiffAt_slice (f := fun r y => (g.position r).symm y) (hg.inverse_smooth t ht x)).of_le
      le_top
  have h2 : ContDiffAt ℝ 2 (fun z : ℝ × Space => (z.1, (g.position t).symm z.2)) (r, x) :=
    contDiffAt_fst.prodMk (h1.comp (r, x) contDiffAt_snd)
  exact ContDiffAt.comp (r, x) (g := fun z : ℝ × Space => g.position z.1 z.2)
    (f := fun z : ℝ × Space => (z.1, (g.position t).symm z.2))
    ((hg.position_smooth r hr _).of_le le_top) h2

private theorem motion_differentiable (hg : SmoothGeometry g a b) {t r : ℝ} (ht : t ∈ Icc a b)
    (hr : r ∈ Icc a b) : Differentiable ℝ (motion g t r) := fun x =>
  (contDiffAt_slice (f := motion g t) (motion_at hg ht hr x)).differentiableAt (by simp)

private theorem motion_region (hg : SmoothGeometry g a b) {t r : ℝ} (ht : t ∈ Icc a b)
    (hr : r ∈ Icc a b) (s : Fin 2) : motion g t r '' g.region s t = g.region s r := by
  rw [← hg.transport_regions t ht s, ← hg.transport_regions r hr s, image_image]
  simp [motion]

private theorem membraneVelocity_at (hg : SmoothGeometry g a b) {t : ℝ} (ht : t ∈ Icc a b)
    (x : Space) : ContDiffAt ℝ 1 (g.membraneVelocity t) x := by
  have h1 : g.membraneVelocity t =
      fun y => fderiv ℝ (fun z : ℝ × Space => motion g t z.1 z.2) (t, y) (1, 0) := by
    funext y
    have h2 := ((motion_at hg ht ht y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    exact h2.deriv
  rw [h1]
  have h3 := (motion_at hg ht ht x).fderiv_right (m := 1) (by norm_num)
  exact (ContDiffAt.comp x (f := fun y : Space => (t, y)) h3 (by fun_prop)).clm_apply
    contDiffAt_const

/-- The material velocity is tangent to the outer wall. -/
private theorem wall_velocity (hg : SmoothGeometry g a b) {t : ℝ} (ht : t ∈ Ioo a b) {x : Space}
    (hx : x ∈ frontier g.domain) : fderiv ℝ g.outerLevel x (g.membraneVelocity t x) = 0 := by
  have ht' := Ioo_subset_Icc_self ht
  have hD := domain_isOpen hg
  have hxt : x ∈ frontier (g.region 1 t) := by
    rw [hg.exterior_boundary t ht']
    exact Or.inr hx
  have hzero : ∀ r ∈ Ioo a b, g.outerLevel (motion g t r x) = 0 := fun r hr => by
    have hr' := Ioo_subset_Icc_self hr
    let e : Space ≃ₜ Space := (g.position t).symm.trans (g.position r)
    have h1 : motion g t r x ∈ frontier (g.region 1 r) := by
      rw [← motion_region hg ht' hr' 1]
      have h2 := e.image_frontier (g.region 1 t)
      exact h2 ▸ ⟨x, hxt, rfl⟩
    rw [hg.exterior_boundary r hr'] at h1
    rcases h1 with h1 | h1
    · exfalso
      rw [← hg.transport_membrane r hr'] at h1
      obtain ⟨y, hy, hyx⟩ := h1
      have h2 : x ∈ g.membrane t := by
        rw [← hg.transport_membrane t ht']
        refine ⟨y, hy, ?_⟩
        rw [(g.position r).injective hyx, Homeomorph.apply_symm_apply]
      have h3 := membrane_subset_domain hg ht' h2
      rw [hD.frontier_eq] at hx
      exact hx.2 h3
    · exact frontier_lt_subset_eq hg.outer_smooth.continuous continuous_const h1
  have h2 : HasDerivAt (fun r => motion g t r x) (g.membraneVelocity t x) t := by
    have h3 := ((motion_at hg ht' ht' x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h3.differentiableAt.hasDerivAt
  have h3 : motion g t t x = x := by simp [motion]
  have h4 := ((hg.outer_smooth.contDiffAt (x := x)).differentiableAt (by simp)).hasFDerivAt
  rw [← h3] at h4
  have h5 := h4.comp_hasDerivAt t h2
  rw [h3] at h5
  have h6 : (g.outerLevel ∘ fun r => motion g t r x) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact hzero r hr
  exact (h5.congr_of_eventuallyEq h6.symm).unique (hasDerivAt_const t 0)

/-- The velocity stays divergence free on the closure of each fluid region. -/
private theorem div_closure (hf : SmoothFields m a b) (he : MembraneEquations m a b) {t : ℝ}
    (ht : t ∈ Ioo a b) {s : Fin 2} {x : Space} (hx : x ∈ closure (g.region s t)) :
    spatialDivergence (m.velocity s t) x = 0 := by
  have ht' := Ioo_subset_Icc_self ht
  have h1 := ((contDiffAt_slice (hf.velocity_smooth s t ht' x hx)).fderiv_right (m := 0)
    le_top).continuousAt
  have h2 : ContinuousAt (spatialDivergence (m.velocity s t)) x := by
    unfold spatialDivergence
    fun_prop
  have h3 : (𝓝[g.region s t] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine tendsto_nhds_unique
    (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := g.region s t)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (he.incompressible t ht s y hy).symm

/-- The energy flux is tangent to the outer wall. -/
private theorem wall_flux (hg : SmoothGeometry g a b) (he : MembraneEquations m a b) {t : ℝ}
    (ht : t ∈ Ioo a b) {x : Space} (hx : x ∈ frontier g.domain) :
    fderiv ℝ g.outerLevel x (energyFlux m 1 t x) = 0 := by
  have hu := he.outer_noSlip t ht x hx
  have hk : ∀ k, mobility m 1 t k x * fderiv ℝ g.outerLevel x
      (gradient (fun z => m.chemicalPotential 1 t z k) x) = 0 := fun k => by
    have h1 := he.outer_solute_noFlux t ht x hx k
    rw [Model.soluteFlux, hu, smul_zero, zero_sub, inner_neg_left, real_inner_smul_left,
      Geometry.outerNormal, real_inner_smul_right, real_inner_comm, neg_eq_zero] at h1
    have h2 : ‖gradient g.outerLevel x‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.2 (hg.outer_regular x hx))
    have h3 : inner ℝ (gradient g.outerLevel x)
        (gradient (fun z => m.chemicalPotential 1 t z k) x) = fderiv ℝ g.outerLevel x
        (gradient (fun z => m.chemicalPotential 1 t z k) x) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h3] at h1
    rw [mobility]
    rcases mul_eq_zero.1 h1 with h4 | h4
    · rw [h4, zero_mul]
    · rw [(mul_eq_zero.1 h4).resolve_left h2, mul_zero]
  have hW : workField (m.velocity 1 t) x = 0 := by simp [workField, hu]
  rw [energyFlux, hu, hW, sub_zero, smul_zero, smul_zero, sub_zero, add_zero, map_add, map_smul,
    wall_velocity hg ht hx, smul_zero, zero_add, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hk, mul_zero]

/-! ### The energy balance -/

/-- The rate of change of the solute free energy. -/
private theorem soluteFreeEnergy_hasDerivAt (hg : SmoothGeometry g a b) (hf : SmoothFields m a b)
    (he : MembraneEquations m a b) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt m.soluteFreeEnergy
      ((∫ x, inner ℝ (m.elasticForce t x) (g.membraneVelocity t x) ∂g.surfaceMeasure t) -
        m.bulkDissipation t - m.passiveDissipation t - m.activePower t) t := by
  have ht' := Ioo_subset_Icc_self ht
  have hψ := level_contDiff hg ht'
  have ho : ContDiff ℝ 2 g.outerLevel := hg.outer_smooth.of_le le_top
  have hreg : ∀ x, g.membraneLevel t x = 0 → fderiv ℝ (g.membraneLevel t) x ≠ 0 := fun x hx =>
    fderiv_ne_zero_of_gradient (hg.membrane_regular t ht' x hx)
  have hK : IsCompact {x | g.membraneLevel t x = 0} := hg.membrane_compact t ht'
  have hKm : MeasurableSet (g.membrane t) := (hg.membrane_compact t ht').isClosed.measurableSet
  have hfin : IsFiniteMeasure ((Measure.euclideanHausdorffMeasure 2 : Measure Space).restrict
    {x | g.membraneLevel t x = 0}) := ⟨hg.surface_finite t ht'⟩
  have hV : ∀ s, ∀ x ∈ closure (g.region s t), ContDiffAt ℝ 1 (energyFlux m s t) x :=
    fun s x hx => energyFlux_at hf ht' hx (membraneVelocity_at hg ht' x)
  -- transport of each region
  have hR : ∀ s, HasDerivAt (fun r => ∫ x in g.region s r, m.entropy (m.concentration s r x))
      (∫ x in g.region s t, (spatialDivergence (energyFlux m s t) x -
        m.bulkDissipationDensity s t x)) t := fun s => by
    have h1 := reynolds (Y := motion g t) (Z := fun r => motion g r t) (Ω := g.region s)
      (f := fun r x => m.entropy (m.concentration s r x)) ht
      (fun r hr x => motion_at hg ht' (Ioo_subset_Icc_self hr) x)
      (fun r hr => motion_differentiable hg (Ioo_subset_Icc_self hr) ht')
      (fun r _ x => by simp [motion]) (fun x => by simp [motion])
      (fun r hr => motion_region hg ht' (Ioo_subset_Icc_self hr) s)
      (region_isOpen hg ht' s).measurableSet (region_compact hg s t)
      (fun r hr x hx => (entropy_comp_at hf (Ioo_subset_Icc_self hr) hx).of_le le_top)
    refine h1.congr_deriv (setIntegral_congr_fun (region_isOpen hg ht' s).measurableSet
      fun x hx => ?_)
    exact interior_identity hf he ht hx (membraneVelocity_at hg ht' x)
  -- the divergence theorem on both sides
  have hV0 := hV 0
  have hV1 := hV 1
  have hK0 := membrane_subset_closure hg ht' 0
  have hK1 := membrane_subset_closure hg ht' 1
  have hc0 := hg.interior_containment t ht'
  rw [region_zero] at hV0 hK0 hc0
  rw [region_one] at hV1 hK1
  obtain ⟨i0, j0, e0⟩ := inner_region hψ hreg hK (domain_isOpen hg) hg.bounded hc0 hK0 hV0
  obtain ⟨i1, j1, e1⟩ := outer_region hψ ho hreg hK hg.bounded
    (fun x hx => fderiv_ne_zero_of_gradient (hg.outer_regular x hx))
    (membrane_subset_domain hg ht') hK1 hV1 fun x hx _ => wall_flux hg he ht hx
  change IntegrableOn _ (g.domain ∩ {x | 0 < g.membraneLevel t x}) at i1
  change ∫ x in g.domain ∩ {x | 0 < g.membraneLevel t x}, _ = _ at e1
  have hsum := HasDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) => hR s
  refine hsum.congr_deriv ?_
  have hpt : ∀ x ∈ g.membrane t, (inner ℝ (energyFlux m 0 t x) (g.normal t x) : ℝ) -
      inner ℝ (energyFlux m 1 t x) (g.normal t x) =
      inner ℝ (m.elasticForce t x) (g.membraneVelocity t x) - m.passiveDissipationDensity t x -
        m.activePowerDensity t x := fun x hx => by
    refine flux_jump he ht hx (normal_norm hg ht' hx) fun z => ?_
    have hu : ∀ s, ContDiffAt ℝ 1 (m.velocity s t) x := fun s =>
      (contDiffAt_slice (hf.velocity_smooth s t ht' x (membrane_subset_closure hg ht' s hx))).of_le
        le_top
    have h1 := inner_gradient_jump (hψ.contDiffAt.of_le (by norm_num)) (hreg x hx) hx (hu 0) (hu 1)
      (fun y hy => by
        have h2 := he.osmotic_slip t ht y hy 0
        rw [← he.osmotic_slip t ht y hy 1] at h2
        exact sub_left_injective h2)
      (by rw [div_closure hf he ht (membrane_subset_closure hg ht' 0 hx),
        div_closure hf he ht (membrane_subset_closure hg ht' 1 hx)]) z
    rw [Geometry.normal, real_inner_smul_left, real_inner_smul_left, h1]
  have j0' : Integrable (fun x => inner ℝ (energyFlux m 0 t x) (g.normal t x))
    (g.surfaceMeasure t) := j0
  have j1' : Integrable (fun x => inner ℝ (energyFlux m 1 t x) (g.normal t x))
    (g.surfaceMeasure t) := j1
  have hbd : (∫ x, inner ℝ (energyFlux m 0 t x) (g.normal t x) ∂g.surfaceMeasure t) -
      ∫ x, inner ℝ (energyFlux m 1 t x) (g.normal t x) ∂g.surfaceMeasure t =
      (∫ x, inner ℝ (m.elasticForce t x) (g.membraneVelocity t x) ∂g.surfaceMeasure t) -
        m.passiveDissipation t - m.activePower t := by
    have k1 : Integrable (fun x => (inner ℝ (m.elasticForce t x) (g.membraneVelocity t x) : ℝ) -
        m.passiveDissipationDensity t x) (g.surfaceMeasure t) :=
      (hf.elasticPower_integrable t ht').sub (hf.passive_integrable t ht')
    rw [← integral_sub j0' j1', Model.passiveDissipation, Model.activePower,
      ← integral_sub (hf.elasticPower_integrable t ht') (hf.passive_integrable t ht'),
      ← integral_sub k1 (hf.active_integrable t ht')]
    exact setIntegral_congr_fun hKm hpt
  rw [Fin.sum_univ_two, Model.bulkDissipation, Fin.sum_univ_two]
  have hb0 := hf.bulk_integrable 0 t ht'
  have hb1 := hf.bulk_integrable 1 t ht'
  rw [region_zero] at hb0 ⊢
  rw [region_one] at hb1 ⊢
  rw [integral_sub i0 hb0, integral_sub i1 hb1, e0, e1]
  change (∫ x, inner ℝ (energyFlux m 0 t x) (g.normal t x) ∂g.surfaceMeasure t) - _ +
      (-(∫ x, inner ℝ (energyFlux m 1 t x) (g.normal t x) ∂g.surfaceMeasure t) - _) = _
  linarith

end Balance

/-- Free-energy identity for finitely many uncharged solutes in an incompressible Stokes
fluid separated by a smooth moving elastic membrane. For general smooth entropy `ω`,
`μₖ = ∂ω/∂cₖ` and `π_w = ω - ∑ cₖ μₖ`; the dilute entropy
`∑ k, k_B T cₖ log cₖ` is included wherever the concentrations are positive.

The total energy satisfies `d(G_S + E_elas)/dt = -I_p - J_p - J_a` at every interior
time. Both passive dissipations are nonnegative. If every membrane pump flux vanishes,
energy is nonincreasing on the entire closed time interval, including its endpoints.

The source's smooth-solution assumptions are expressed by regular level sets, a smooth
material parametrization, smooth one-sided field extensions, an open entropy domain,
nonnegative concentrations and diffusion coefficients, positive viscosity and thermal
energy, integrable densities, and continuity of total energy at the time endpoints.
The energy functional depends on the membrane configuration; its prescribed elastic
variation is a hypothesis, while the total-energy identity is a conclusion.

Source: Y. Mori, C. Liu and R. S. Eisenberg, "A Model of Electrodiffusion and Osmotic
Water Flow and its Energetic Structure" (2011), Section 2, Theorem 2.1,
https://doi.org/10.48550/arXiv.1101.5193. The source takes one diffusion coefficient
per solute and a hyperelastic membrane; the source does not prove the identity for
diffusion coefficients that differ between the two regions or for an elastic energy
given only through its power identity. -/
theorem membrane_free_energy_identity (g : Geometry) (N : ℕ) (m : Model g N)
    (a b : ℝ) (hab : a < b) (hgeometry : SmoothGeometry g a b)
    (hfields : SmoothFields m a b) (hequations : MembraneEquations m a b) :
    (∀ t ∈ Ioo a b,
      HasDerivAt m.totalFreeEnergy
        (-m.bulkDissipation t - m.passiveDissipation t - m.activePower t) t) ∧
    (∀ t ∈ Icc a b, 0 ≤ m.bulkDissipation t) ∧
    (∀ t ∈ Icc a b, 0 ≤ m.passiveDissipation t) ∧
    ((∀ t ∈ Icc a b, ∀ x ∈ g.membrane t, ∀ k, m.activeSoluteFlux t x k = 0) →
      AntitoneOn m.totalFreeEnergy (Icc a b)) := by
  have _ := hab
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt m.totalFreeEnergy
      (-m.bulkDissipation t - m.passiveDissipation t - m.activePower t) t := fun t ht => by
    refine ((soluteFreeEnergy_hasDerivAt hgeometry hfields hequations ht).add
      (hequations.elastic_variation t ht)).congr_deriv ?_
    ring
  have hbulk : ∀ t ∈ Icc a b, 0 ≤ m.bulkDissipation t := fun t ht => by
    refine Finset.sum_nonneg fun s _ =>
      setIntegral_nonneg (region_isOpen hgeometry ht s).measurableSet fun x hx => ?_
    have hc := (hfields.concentration_admissible s t ht x (subset_closure hx)).2
    refine add_nonneg (mul_nonneg hfields.viscosity_pos.le
      (Finset.sum_nonneg fun j _ => sq_nonneg _)) (Finset.sum_nonneg fun k _ => ?_)
    exact mul_nonneg (div_nonneg (mul_nonneg (hc k) (hfields.diffusion_nonneg s k))
      hfields.thermalEnergy_pos.le) (sq_nonneg _)
  have hKm : ∀ t ∈ Icc a b, MeasurableSet (g.membrane t) := fun t ht =>
    (hgeometry.membrane_compact t ht).isClosed.measurableSet
  have hpass : ∀ t ∈ Icc a b, 0 ≤ m.passiveDissipation t := fun t ht =>
    setIntegral_nonneg (hKm t ht) fun x hx => add_nonneg (hequations.water_passive t ht x hx)
      (Finset.sum_nonneg fun k _ => hequations.solute_passive t ht x hx k)
  refine ⟨hderiv, hbulk, hpass, fun hactive => ?_⟩
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hfields.energy_continuous
    (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Icc] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    have ht' := Ioo_subset_Icc_self ht
    have h0 : m.activePower t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      exact Finset.sum_eq_zero fun k _ => by rw [hactive t ht' x hx k, mul_zero]
    rw [(hderiv t ht).deriv, h0]
    linarith [hbulk t ht', hpass t ht']

end WantedExt.Biology.MembraneFreeEnergyWanted
