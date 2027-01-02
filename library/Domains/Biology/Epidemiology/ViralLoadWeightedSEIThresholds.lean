/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Domains.Biology.Epidemiology.SEIRGlobalStability
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import MathlibExt.Analysis.ODE.ScalarLinearPositivity

/-!
# Threshold dynamics of the viral-load-weighted SEI model

Chhetri and Dasu reduce a within-host model of COVID-19 to one number, the area under the viral
load curve `N_h = α (∫_{d₁}^{d₂} U*(s) ds) / (y + μ_v)`, which scales transmission and
disease-induced death in a between-host SEI model. Here "area" means the model's value, the integral
of `α U*(s) / (y + μ_v)`, where production and loss of virions balance. It need not equal the
integral of a separately evolving viral load over the same window.

Throughout, `S`, `E` and `I` are the susceptible, exposed and infectious hosts, all rates and
coefficients are positive, and the infected-cell trajectory `U*` of the within-host model is
integrable and positive on the window `[d₁, d₂]` with `0 ≤ d₁ < d₂` (`Params.Positive`). The model
weight `N_h = α (∫_{d₁}^{d₂} U*(s) ds) / (y + μ_v)` scales transmission and disease-induced death in
the between-host model

`S' = Λ - β N_h S I - μ S`, `E' = β N_h S I - (μ + π + γ₁) E`, `I' = π E - (μ + γ₂ + d N_h) I`.

Solutions satisfy these equations at every time `t ≥ 0`. The basic reproduction number is
`R₀ = β N_h Λ π / (μ (μ + π + γ₁) (μ + γ₂ + d N_h))`, and `Ω` is the set of states with
`S, E, I ≥ 0` and `S + E + I ≤ Λ / μ`. Stability is meant for the solutions that start in `Ω`.

## Main result

* `viralLoadWeightedSEI_threshold_dynamics`: positive initial values give positive solutions; `Ω` is
  positively invariant, and for solutions with nonnegative initial values and every `ε > 0` the
  total is eventually at most `Λ / μ + ε`. For `R₀ < 1` the infection-free equilibrium
  `(Λ / μ, 0, 0)` is globally asymptotically stable in `Ω`; for `R₀ > 1` it is unstable, and there
  is exactly one equilibrium with positive coordinates. As `β` varies, there is a forward
  transcritical bifurcation at `R₀ = 1`. The within-host quantities enter the equations and `R₀`
  only through `N_h`. With all other data fixed, an increase of `y` strictly decreases `N_h` and
  `R₀`, and so does a replacement of `U*` by an integrable `U` with `0 < U(s) < U*(s)` at every
  point of the window.

## Implementation notes

* **Below the threshold.** With `N = Λ / μ`, `a = μ + π + γ₁`, `b = μ + γ₂ + d N_h` and
  `β N_h N / b < c < a / π`, the function `N - S + M (E + c I)` with a suitable `M > 0` decays
  exponentially along the solutions in `Ω`.
* **Above the threshold.** Put `k = β N_h`, `σ = π + γ₁` and `J = (σ / π) I`. Together with a
  removed coordinate that satisfies `R' = (b - μ) J - μ R`, the triple `(S, E, J)` gives a solution
  of the SEIR model with births and deaths of `Domains.Biology.Epidemiology.SEIRGlobalStability`,
  with reference population `N`, transmission coefficient `k π N / σ`, progression rate `σ`,
  recovery rate `b - μ`, birth input `μ N` and death rate `μ`. The threshold is the same. By a
  Lyapunov function the first three coordinates of its endemic equilibrium are stable for the
  solutions with positive initial triples and attract them, and this carries over under the
  invertible rescaling. So solutions that start with a small infection close to the infection-free
  equilibrium do not stay close to it.

## References

* B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale model
  for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024), 20240006,
  https://doi.org/10.1515/cmb-2024-0006; arXiv:2108.12150v1, Sections 2.1–2.4 (not read;
  unverified).
-/

@[expose] public section

namespace WantedExt.Biology.ViralLoadWeightedSEIThresholdsWanted

open Filter MeasureTheory Set Topology intervalIntegral

noncomputable section

/-- The between-host compartments `(S, E, I)`: susceptible, exposed and infectious hosts.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eqs. (2.18)–(2.20). -/
abbrev State := Fin 3 → ℝ

/-- Parameters of the nested viral-load-weighted SEI model. The within-host infected-cell
trajectory `Ustar` is observed over `[d1, d2]`; `alpha` is the virion production rate per infected
cell, `clearance` the immune clearance rate of virions and `muV` their natural decay rate. The
between-host parameters are recruitment `Lambda`, transmission `beta`, natural mortality `mu`,
progression `pi`, exposed and infectious recovery `gamma1` and `gamma2`, and disease-induced death
coefficient `d`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eqs. (2.17)–(2.20). -/
structure Params where
  /-- Recruitment rate `Λ`. -/
  Lambda : ℝ
  /-- Between-host transmission coefficient `β`. -/
  beta : ℝ
  /-- Virion production rate per infected cell `α`. -/
  alpha : ℝ
  /-- Immune clearance rate of virions `y`. -/
  clearance : ℝ
  /-- Natural virion decay rate `μ_v`. -/
  muV : ℝ
  /-- Beginning `d₁` of the infectious window. -/
  d1 : ℝ
  /-- End `d₂` of the infectious window. -/
  d2 : ℝ
  /-- Within-host infected-cell trajectory `U*`. -/
  Ustar : ℝ → ℝ
  /-- Natural host mortality rate `μ`. -/
  mu : ℝ
  /-- Progression rate `π` from exposed to infectious. -/
  pi : ℝ
  /-- Recovery rate `γ₁` from the exposed compartment. -/
  gamma1 : ℝ
  /-- Recovery rate `γ₂` from the infectious compartment. -/
  gamma2 : ℝ
  /-- Disease-induced death coefficient `d`. -/
  d : ℝ

/-- The viral-load weight
`N_h = α (∫_{d₁}^{d₂} U*(s) ds) / (y + μ_v)` supplied by the within-host model, the area under
the viral load curve over the infectious window `[d₁, d₂]`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eq. (2.17). -/
def Params.Nh (P : Params) : ℝ :=
  P.alpha * (∫ s in P.d1..P.d2, P.Ustar s) / (P.clearance + P.muV)

/-- The biological assumptions: all rates are positive, the infectious window has positive length,
and the integrable within-host infected-cell trajectory is positive throughout that window.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1. -/
def Params.Positive (P : Params) : Prop :=
  0 < P.Lambda ∧ 0 < P.beta ∧ 0 < P.alpha ∧ 0 < P.clearance ∧ 0 < P.muV ∧
    0 ≤ P.d1 ∧ P.d1 < P.d2 ∧ IntervalIntegrable P.Ustar volume P.d1 P.d2 ∧
    (∀ s ∈ Icc P.d1 P.d2, 0 < P.Ustar s) ∧ 0 < P.mu ∧ 0 < P.pi ∧
    0 < P.gamma1 ∧ 0 < P.gamma2 ∧ 0 < P.d

/-- The basic reproduction number as a function of the viral-load weight `n`, all between-host
parameters fixed: `n ↦ β n Λ π / (μ (μ + π + γ₁) (μ + γ₂ + d n))`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3, eq. (2.26). -/
def Params.r0OfNh (P : Params) (n : ℝ) : ℝ :=
  P.beta * n * P.Lambda * P.pi /
    (P.mu * (P.mu + P.pi + P.gamma1) * (P.mu + P.gamma2 + P.d * n))

/-- The basic reproduction number
`R₀ = β N_h Λ π / (μ (μ + π + γ₁) (μ + γ₂ + d N_h))`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3, eq. (2.26). -/
def Params.R0 (P : Params) : ℝ := P.r0OfNh P.Nh

/-- The SEI vector field
`(Λ - β N_h S I - μ S, β N_h S I - (μ + π + γ₁) E,
π E - (μ + γ₂ + d N_h) I)`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eqs. (2.18)–(2.20). -/
def Params.field (P : Params) (x : State) : State :=
  ![P.Lambda - P.beta * P.Nh * x 0 * x 2 - P.mu * x 0,
    P.beta * P.Nh * x 0 * x 2 - (P.mu + P.pi + P.gamma1) * x 1,
    P.pi * x 1 - (P.mu + P.gamma2 + P.d * P.Nh) * x 2]

/-- A forward solution of the viral-load-weighted SEI model: `x` has derivative `field (x t)` at
every time `t ≥ 0`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eqs. (2.18)–(2.20). -/
def Params.IsSolution (P : Params) (x : ℝ → State) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (P.field (x t)) t

/-- All three population coordinates are nonnegative.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.2. -/
def NonnegativeState (x : State) : Prop := ∀ i, 0 ≤ x i

/-- All three population coordinates are strictly positive.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Lemma 1. -/
def PositiveState (x : State) : Prop := ∀ i, 0 < x i

/-- The positively invariant region
`Ω = {(S, E, I) ∈ ℝ³₊ | S + E + I ≤ Λ / μ}`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Lemma 2. -/
def Params.feasibleRegion (P : Params) : Set State :=
  {x | NonnegativeState x ∧ x 0 + x 1 + x 2 ≤ P.Lambda / P.mu}

/-- The infection-free equilibrium `(Λ / μ, 0, 0)`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3. -/
def Params.infectionFree (P : Params) : State := ![P.Lambda / P.mu, 0, 0]

/-- The endemic equilibrium. Writing
`I* = μ (R₀ - 1) / (β N_h)`, this is
`(Λ / (β N_h I* + μ), (μ + γ₂ + d N_h) I* / π, I*)`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3. -/
def Params.endemic (P : Params) : State :=
  let Istar := P.mu * (P.R0 - 1) / (P.beta * P.Nh)
  ![P.Lambda / (P.beta * P.Nh * Istar + P.mu),
    (P.mu + P.gamma2 + P.d * P.Nh) * Istar / P.pi, Istar]

/-- A state is an equilibrium of the SEI field.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3. -/
def Params.IsEquilibrium (P : Params) (e : State) : Prop := P.field e = 0

/-- A positive equilibrium is the only equilibrium in the open positive octant.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Theorem 6. -/
def Params.IsUniquePositiveEquilibrium (P : Params) (e : State) : Prop :=
  P.IsEquilibrium e ∧ PositiveState e ∧
    ∀ z, P.IsEquilibrium z → PositiveState z → z = e

/-- Lyapunov stability relative to a set `D` of biologically admissible initial states: solutions
from `D` that start close enough to `e` stay within any prescribed distance of `e`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.3 (Theorems 3 and 5). -/
def Params.IsLyapunovStableOn (P : Params) (D : Set State) (e : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, P.IsSolution x → x 0 ∈ D → dist (x 0) e < δ →
    ∀ t, 0 ≤ t → dist (x t) e < ε

/-- Local asymptotic stability relative to a set `D` of initial states: Lyapunov stability, and
every solution from `D` close enough to `e` converges to `e`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Theorem 3. -/
def Params.IsLocallyAsymptoticallyStableOn (P : Params) (D : Set State) (e : State) : Prop :=
  P.IsLyapunovStableOn D e ∧
    ∃ δ > 0, ∀ x, P.IsSolution x → x 0 ∈ D → dist (x 0) e < δ →
      Tendsto x atTop (𝓝 e)

/-- Global asymptotic stability relative to a set `D` of initial states: Lyapunov stability, and
every solution from `D` converges to `e`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Theorem 5. -/
def Params.IsGloballyAsymptoticallyStableOn (P : Params) (D : Set State) (e : State) : Prop :=
  P.IsLyapunovStableOn D e ∧
    ∀ x, P.IsSolution x → x 0 ∈ D → Tendsto x atTop (𝓝 e)

/-- Instability relative to a set `D` of biologically admissible initial states: `e` is not
Lyapunov stable relative to `D`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Theorem 3. -/
def Params.IsUnstableOn (P : Params) (D : Set State) (e : State) : Prop :=
  ¬P.IsLyapunovStableOn D e

/-- Positive invariance of a set under every forward solution.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Lemma 2. -/
def Params.IsPositivelyInvariant (P : Params) (D : Set State) : Prop :=
  ∀ x, P.IsSolution x → x 0 ∈ D → ∀ t, 0 ≤ t → x t ∈ D

/-- Attraction to the feasible region: every nonnegative solution eventually enters every
`ε`-enlargement of the population bound `S + E + I ≤ Λ / μ`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Lemma 2. -/
def Params.FeasibleRegionAttracts (P : Params) : Prop :=
  ∀ x, P.IsSolution x → NonnegativeState (x 0) → ∀ ε > 0,
    ∃ T ≥ 0, ∀ t ≥ T, x t 0 + x t 1 + x t 2 ≤ P.Lambda / P.mu + ε

/-- Replace the transmission coefficient while holding every other parameter fixed.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.4. -/
def Params.withBeta (P : Params) (beta : ℝ) : Params := { P with beta := beta }

/-- Replace the immune clearance rate `y` of virions while holding every other parameter fixed.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eq. (2.17). -/
def Params.withClearance (P : Params) (y : ℝ) : Params := { P with clearance := y }

/-- Replace the within-host infected-cell trajectory `U*` while holding every other parameter
fixed.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1, eq. (2.17). -/
def Params.withUstar (P : Params) (U : ℝ → ℝ) : Params := { P with Ustar := U }

/-- Two parameter sets share their between-host parameters `Λ, β, μ, π, γ₁, γ₂, d`; they may
differ in the within-host quantities `α, y, μ_v, d₁, d₂, U*`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1. -/
def Params.SameBetweenHost (P Q : Params) : Prop :=
  Q.Lambda = P.Lambda ∧ Q.beta = P.beta ∧ Q.mu = P.mu ∧ Q.pi = P.pi ∧
    Q.gamma1 = P.gamma1 ∧ Q.gamma2 = P.gamma2 ∧ Q.d = P.d

/-- The transmission coefficient `β* = μ (μ + π + γ₁) (μ + γ₂ + d N_h) / (N_h Λ π)` at which
`R₀ = 1`.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.4. -/
def Params.betaCritical (P : Params) : ℝ :=
  P.mu * (P.mu + P.pi + P.gamma1) * (P.mu + P.gamma2 + P.d * P.Nh) /
    (P.Nh * P.Lambda * P.pi)

/-- Forward transcritical bifurcation at `β = β*`, the transmission coefficient varying and every
other parameter fixed: `R₀ = 1` at `β*` and the endemic equilibrium meets the infection-free one
there; for `β < β*` the infection-free equilibrium is locally asymptotically stable and there is
no positive equilibrium; and for `β` slightly above `β*` the infection-free equilibrium is unstable
and the endemic equilibrium is the unique positive equilibrium and is locally asymptotically
stable.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.4, Theorem 8. -/
def Params.HasForwardTranscriticalBifurcation (P : Params) : Prop :=
  0 < P.betaCritical ∧ (P.withBeta P.betaCritical).R0 = 1 ∧
    (P.withBeta P.betaCritical).endemic = (P.withBeta P.betaCritical).infectionFree ∧
    (∀ beta, 0 < beta → beta < P.betaCritical →
      (P.withBeta beta).IsLocallyAsymptoticallyStableOn
          (P.withBeta beta).feasibleRegion (P.withBeta beta).infectionFree ∧
        ∀ z, (P.withBeta beta).IsEquilibrium z → ¬PositiveState z) ∧
    ∃ ε > 0, ∀ beta, P.betaCritical < beta → beta < P.betaCritical + ε →
      (P.withBeta beta).IsUnstableOn
          (P.withBeta beta).feasibleRegion (P.withBeta beta).infectionFree ∧
        (P.withBeta beta).IsUniquePositiveEquilibrium (P.withBeta beta).endemic ∧
        (P.withBeta beta).IsLocallyAsymptoticallyStableOn
          (P.withBeta beta).feasibleRegion (P.withBeta beta).endemic

/-! ### The three equations with abstract rates

Throughout this part the field is `core L μ a b k p`, that is
`(L - k S I - μ S, k S I - a E, p E - b I)` with real rates, and solutions are those of `IsSol`. -/

section Core

private def core (L μ a b k p : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![L - k * x 0 * x 2 - μ * x 0, k * x 0 * x 2 - a * x 1, p * x 1 - b * x 2]

-- `x` has the derivative `core (x t)` at every time `t ≥ 0`.
private def IsSol (L μ a b k p : ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (core L μ a b k p (x t)) t

variable {L μ a b k p : ℝ}

private theorem core_contDiff : ContDiff ℝ 1 (core L μ a b k p) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ 1 fun x : Fin 3 → ℝ => L - k * x 0 * x 2 - μ * x 0
    fun_prop
  · change ContDiff ℝ 1 fun x : Fin 3 → ℝ => k * x 0 * x 2 - a * x 1
    fun_prop
  · change ContDiff ℝ 1 fun x : Fin 3 → ℝ => p * x 1 - b * x 2
    fun_prop

private theorem IsSol.coord {x : ℝ → Fin 3 → ℝ} (h : IsSol L μ a b k p x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => x s 0) (L - k * x t 0 * x t 2 - μ * x t 0) t ∧
      HasDerivAt (fun s => x s 1) (k * x t 0 * x t 2 - a * x t 1) t ∧
        HasDerivAt (fun s => x s 2) (p * x t 1 - b * x t 2) t := by
  have h1 := hasDerivAt_pi.1 (h t ht)
  exact ⟨h1 0, h1 1, h1 2⟩

-- If `w' ≤ -ρ w` on `[0, ∞)`, then `w t ≤ w 0 * exp (-ρ t)`.
private theorem le_mul_exp {w w' : ℝ → ℝ} {ρ : ℝ} (hw : ∀ t, 0 ≤ t → HasDerivAt w (w' t) t)
    (h : ∀ t, 0 ≤ t → w' t ≤ -ρ * w t) {t : ℝ} (ht : 0 ≤ t) :
    w t ≤ w 0 * Real.exp (-(ρ * t)) := by
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun s => w s * Real.exp (ρ * s))
      ((w' s + ρ * w s) * Real.exp (ρ * s)) s := fun s hs =>
    ((hw s hs).mul ((hasDerivAt_id s).const_mul ρ).exp).congr_deriv (by
      simp only [id]
      ring)
  have hanti : AntitoneOn (fun s => w s * Real.exp (ρ * s)) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs =>
        mul_nonpos_of_nonpos_of_nonneg (by linarith [h s (interior_subset hs)])
          (Real.exp_pos _).le
  have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h1

-- For `L ≥ 0`, `k ≥ 0` and `p ≥ 0` nonnegative initial values give nonnegative solutions.
private theorem IsSol.nonneg {x : ℝ → Fin 3 → ℝ} (h : IsSol L μ a b k p x) (hL : 0 ≤ L)
    (hk : 0 ≤ k) (hp : 0 ≤ p) (h0 : ∀ i, 0 ≤ x 0 i) {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    0 ≤ x t i := by
  refine MathlibExt.Analysis.ODE.preserves_nonnegative_of_lipschitzOnWith_of_inward
    (f := fun _ => core L μ a b k p) (I := Ici 0) ordConnected_Ici (fun s _ u _ _ R => ?_)
    (fun s _ y hy j hj => ?_) (fun s hs => (h s hs).hasDerivWithinAt) (mem_Ici.2 le_rfl) h0 t ht
    ht i
  · obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : Fin 3 → ℝ) R)
      (core_contDiff (L := L) (μ := μ) (a := a) (b := b) (k := k)
        (p := p)).locallyLipschitz.locallyLipschitzOn
    exact ⟨K, fun _ _ => hK⟩
  · have h0 := hy 0
    have h1 := hy 1
    have h2 := hy 2
    fin_cases j
    · simp only [Fin.zero_eta] at hj
      simpa [core, hj] using hL
    · simp only [Fin.mk_one] at hj
      simpa [core, hj] using mul_nonneg (mul_nonneg hk h0) h2
    · simp only [Fin.reduceFinMk] at hj
      simpa [core, hj] using mul_nonneg hp h1

-- For `L, k, p ≥ 0`, `μ > 0`, `μ + p ≤ a`, `μ ≤ b` and nonnegative initial values, the total minus
-- `L / μ` is at most its initial value times `exp (-μ t)`.
private theorem IsSol.total_le {x : ℝ → Fin 3 → ℝ} (h : IsSol L μ a b k p x) (hL : 0 ≤ L)
    (hμ : 0 < μ) (hk : 0 ≤ k) (hp : 0 ≤ p) (ha : μ + p ≤ a) (hb : μ ≤ b) (h0 : ∀ i, 0 ≤ x 0 i)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 0 + x t 1 + x t 2 - L / μ ≤ (x 0 0 + x 0 1 + x 0 2 - L / μ) * Real.exp (-(μ * t)) := by
  refine le_mul_exp (w := fun s => x s 0 + x s 1 + x s 2 - L / μ) (fun s hs =>
    (((h.coord hs).1.add (h.coord hs).2.1).add (h.coord hs).2.2).sub_const _) (fun s hs => ?_) ht
  have h1 := h.nonneg hL hk hp h0 hs 1
  have h2 := h.nonneg hL hk hp h0 hs 2
  have h3 : μ * (L / μ) = L := mul_div_cancel₀ L hμ.ne'
  nlinarith [mul_nonneg (sub_nonneg.2 ha) h1, mul_nonneg (sub_nonneg.2 hb) h2]

-- For `L, k, p ≥ 0`, `μ > 0`, `μ + p ≤ a` and `μ ≤ b`, positive initial values give positive
-- solutions.
private theorem IsSol.pos {x : ℝ → Fin 3 → ℝ} (h : IsSol L μ a b k p x) (hL : 0 ≤ L)
    (hμ : 0 < μ) (hk : 0 ≤ k) (hp : 0 ≤ p) (ha : μ + p ≤ a) (hb : μ ≤ b) (h0 : ∀ i, 0 < x 0 i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) : 0 < x t i := by
  have hn := fun s (hs : 0 ≤ s) => h.nonneg hL hk hp (fun j => (h0 j).le) hs
  let B := L / μ + |x 0 0 + x 0 1 + x 0 2 - L / μ|
  have hB : ∀ s, 0 ≤ s → x s 2 ≤ B := fun s hs => by
    have h1 := h.total_le hL hμ hk hp ha hb (fun j => (h0 j).le) hs
    have h2 : (x 0 0 + x 0 1 + x 0 2 - L / μ) * Real.exp (-(μ * s)) ≤
        |x 0 0 + x 0 1 + x 0 2 - L / μ| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by
          have := mul_nonneg hμ.le hs
          linarith)))
    have h3 := hn s hs 0
    have h4 := hn s hs 1
    simp only [B]
    linarith
  fin_cases i
  · refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt
      (u := fun s => x s 0) (k := k * B + μ)
      (fun s hs => (h.coord hs).1.hasDerivWithinAt) (fun s hs => ?_) (h0 0) ht
    have h1 := mul_le_mul_of_nonneg_left (hB s hs) (mul_nonneg hk (hn s hs 0))
    linarith
  · refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt
      (u := fun s => x s 1) (k := a)
      (fun s hs => (h.coord hs).2.1.hasDerivWithinAt) (fun s hs => ?_) (h0 1) ht
    have h1 := mul_nonneg (mul_nonneg hk (hn s hs 0)) (hn s hs 2)
    linarith
  · refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt
      (u := fun s => x s 2) (k := b)
      (fun s hs => (h.coord hs).2.2.hasDerivWithinAt) (fun s hs => ?_) (h0 2) ht
    have h1 := mul_nonneg hp (hn s hs 1)
    linarith

-- For `L, μ, k, p > 0`, `μ + p ≤ a`, `μ ≤ b` and `k (L / μ) p < a b`: solutions with nonnegative
-- initial values of sum at most `L / μ` approach `(L / μ, 0, 0)` exponentially, with constants that
-- do not depend on the solution.
private theorem exists_decay (hL : 0 < L) (hμ : 0 < μ) (hk : 0 < k) (hp : 0 < p)
    (ha : μ + p ≤ a) (hb : μ ≤ b) (hR : k * (L / μ) * p < a * b) :
    ∃ C > 0, ∃ ρ > 0, ∀ x, IsSol L μ a b k p x → (∀ i, 0 ≤ x 0 i) →
      x 0 0 + x 0 1 + x 0 2 ≤ L / μ → ∀ t, 0 ≤ t →
        dist (x t) ![L / μ, 0, 0] ≤ C * dist (x 0) ![L / μ, 0, 0] * Real.exp (-(ρ * t)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  let N := L / μ
  have hN : 0 < N := div_pos hL hμ
  have hLN : L = μ * N := (mul_div_cancel₀ L hμ.ne').symm
  obtain ⟨c, hc1, hc2⟩ : ∃ c, k * N / b < c ∧ c < a / p := exists_between (by
    rw [div_lt_div_iff₀ hb0 hp]
    exact hR)
  have hc0 : 0 < c := (div_pos (mul_pos hk hN) hb0).trans hc1
  have hκ₁ : 0 < a - c * p := by
    rw [lt_div_iff₀ hp] at hc2
    linarith
  have hκ₂ : 0 < c * b - k * N := by
    rw [div_lt_iff₀ hb0] at hc1
    linarith
  let κ₁ := a - c * p
  let κ₂ := c * b - k * N
  let M := 2 * (k * N) / κ₂
  have hM : 0 < M := div_pos (by positivity) hκ₂
  have hMκ : M * κ₂ = 2 * (k * N) := div_mul_cancel₀ _ hκ₂.ne'
  let ρ := min μ (min κ₁ (κ₂ / (2 * c)))
  have hρ : 0 < ρ := lt_min hμ (lt_min hκ₁ (by positivity))
  have hρ1 : ρ ≤ μ := min_le_left _ _
  have hρ2 : ρ ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ * (2 * c) ≤ κ₂ := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(1 + 1 / M + 1 / (M * c)) * (1 + M + M * c), by positivity, ρ, hρ,
    fun x h h0 htot t ht => ?_⟩
  have hn := fun s (hs : 0 ≤ s) => h.nonneg hL.le hk.le hp.le h0 hs
  have hS : ∀ s, 0 ≤ s → x s 0 ≤ N := fun s hs => by
    have h1 := h.total_le hL.le hμ hk.le hp.le ha hb h0 hs
    have h2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 htot) (Real.exp_pos (-(μ * s))).le
    have h3 := hn s hs 1
    have h4 := hn s hs 2
    simp only [N]
    linarith
  let V : ℝ → ℝ := fun s => N - x s 0 + M * (x s 1 + c * x s 2)
  have hV : V t ≤ V 0 * Real.exp (-(ρ * t)) := by
    refine le_mul_exp (fun s hs => ((h.coord hs).1.const_sub N).add
      (((h.coord hs).2.1.add ((h.coord hs).2.2.const_mul c)).const_mul M)) (fun s hs => ?_) ht
    have h1 := hS s hs
    have h2 := hn s hs 1
    have h3 := hn s hs 2
    have h4 : k * x s 0 * x s 2 ≤ k * N * x s 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hk.le) h3
    have h5 : M * (k * x s 0 * x s 2) ≤ M * (k * N * x s 2) := mul_le_mul_of_nonneg_left h4 hM.le
    have h6 : ρ * (N - x s 0) ≤ μ * (N - x s 0) :=
      mul_le_mul_of_nonneg_right hρ1 (sub_nonneg.2 h1)
    have h7 : ρ * (M * x s 1) ≤ κ₁ * (M * x s 1) :=
      mul_le_mul_of_nonneg_right hρ2 (mul_nonneg hM.le h2)
    have h8 : ρ * (2 * c) * (M * x s 2) ≤ κ₂ * (M * x s 2) :=
      mul_le_mul_of_nonneg_right hρ3 (mul_nonneg hM.le h3)
    have h9 : M * κ₂ * x s 2 = 2 * (k * N) * x s 2 := by rw [hMκ]
    have e1 : κ₁ = a - c * p := rfl
    have e2 : κ₂ = c * b - k * N := rfl
    rw [e1] at h7
    rw [e2] at h8 h9
    change _ ≤ -ρ * (N - x s 0 + M * (x s 1 + c * x s 2))
    rw [hLN]
    linarith
  -- comparison of `V` with the distance
  have hdist : ∀ s, 0 ≤ s → dist (x s) ![N, 0, 0] ≤ (1 + 1 / M + 1 / (M * c)) * V s := by
    intro s hs
    have h1 := sub_nonneg.2 (hS s hs)
    have h2 := hn s hs 1
    have h3 := hn s hs 2
    have h4 : 0 ≤ V s := by simp only [V]; positivity
    have h5 : x s 1 ≤ 1 / M * V s := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hM]
      simp only [V]
      nlinarith [mul_nonneg hM.le (mul_nonneg hc0.le h3)]
    have h6 : x s 2 ≤ 1 / (M * c) * V s := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (mul_pos hM hc0)]
      simp only [V]
      nlinarith [mul_nonneg hM.le h2]
    have h7 : N - x s 0 ≤ V s := by
      simp only [V]
      nlinarith [mul_nonneg hM.le (add_nonneg h2 (mul_nonneg hc0.le h3))]
    have h8 : 0 ≤ 1 / M * V s := by positivity
    have h9 : 0 ≤ 1 / (M * c) * V s := by positivity
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.dist_eq]
      rw [abs_sub_comm, abs_of_nonneg h1]
      linarith
    · change |x s 1 - 0| ≤ _
      rw [sub_zero, abs_of_nonneg h2]
      linarith
    · change |x s 2 - 0| ≤ _
      rw [sub_zero, abs_of_nonneg h3]
      linarith
  have hV0 : V 0 ≤ (1 + M + M * c) * dist (x 0) ![N, 0, 0] := by
    have h1 := dist_le_pi_dist (x 0) ![N, 0, 0] 0
    have h2 := dist_le_pi_dist (x 0) ![N, 0, 0] 1
    have h3 := dist_le_pi_dist (x 0) ![N, 0, 0] 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.dist_eq,
      sub_zero] at h1 h2 h3
    rw [abs_sub_comm] at h1
    have h4 := (le_abs_self _).trans h1
    have h5 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hM.le
    have h6 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3) (mul_pos hM hc0).le
    simp only [V]
    linarith
  calc dist (x t) ![N, 0, 0] ≤ (1 + 1 / M + 1 / (M * c)) * V t := hdist t ht
    _ ≤ (1 + 1 / M + 1 / (M * c)) * ((1 + M + M * c) * dist (x 0) ![N, 0, 0] *
        Real.exp (-(ρ * t))) := by
        refine mul_le_mul_of_nonneg_left (hV.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hV0 (Real.exp_pos _).le
    _ = _ := by ring

/-! ### Above the threshold -/

-- For `μ, k, p, a, b > 0`, the only possible zero of `core` with positive coordinates
-- (`core_eq_zero`, `coreEndemic_pos`).
private def coreEndemic (L μ a b k p : ℝ) : Fin 3 → ℝ :=
  ![a * b / (k * p), μ * (L / μ - a * b / (k * p)) / a,
    p * (μ * (L / μ - a * b / (k * p)) / a) / b]

open MathlibExt.Biology.Epidemiology in
-- For `L, μ, p > 0` and `μ + p ≤ a`, put `σ = a - μ`, `N = L / μ` and `J = (σ / p) I`. For some
-- removed coordinate `R`, the functions `(S, E, J, R)` solve the SEIR model with births and deaths
-- with transmission coefficient `k p N / σ`, progression rate `σ`, recovery rate `b - μ`, death
-- rate `μ` and reference population `N`.
private theorem IsSol.exists_seir {x : ℝ → Fin 3 → ℝ} (h : IsSol L μ a b k p x) (hL : 0 < L)
    (hμ : 0 < μ) (hp : 0 < p) (ha : μ + p ≤ a) :
    ∃ R : ℝ → ℝ, SEIRVital.IsSolution (k * p * (L / μ) / (a - μ)) (a - μ) (b - μ) μ (L / μ)
      (fun t => x t 0) (fun t => x t 1) (fun t => (a - μ) / p * x t 2) R := by
  have hσ : 0 < a - μ := by linarith
  have hN : 0 < L / μ := div_pos hL hμ
  let g : ℝ → ℝ := fun s => (b - μ) * ((a - μ) / p * x (max s 0) 2) * Real.exp (μ * s)
  have hg : Continuous g := by
    have h1 : ContinuousOn (fun s => x s 2) (Ici 0) := fun s hs =>
      (h.coord hs).2.2.continuousAt.continuousWithinAt
    have h2 : Continuous fun s : ℝ => x (max s 0) 2 :=
      h1.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right _ _
    exact (continuous_const.mul (continuous_const.mul h2)).mul (by fun_prop)
  refine ⟨fun t => (∫ s in (0 : ℝ)..t, g s) * Real.exp (-(μ * t)), fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · refine (h.coord ht).1.congr_deriv ?_
    field_simp
  · refine (h.coord ht).2.1.congr_deriv ?_
    field_simp
    ring
  · refine ((h.coord ht).2.2.const_mul ((a - μ) / p)).congr_deriv ?_
    field_simp
    ring
  · have h1 := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
    have h2 := ((hasDerivAt_id t).const_mul μ).neg.exp
    refine (h1.mul h2).congr_deriv ?_
    have h3 : Real.exp (μ * t) * Real.exp (-(μ * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [g, max_eq_left ht, id, Pi.neg_apply]
    linear_combination ((b - μ) * ((a - μ) / p * x t 2)) * h3

open MathlibExt.Biology.Epidemiology in
-- For `L, μ, k, p > 0`, `μ + p ≤ a` and `μ ≤ b`: the reproduction number and the endemic state of
-- that SEIR model in the rates of `core`.
private theorem seir_constants (hL : 0 < L) (hμ : 0 < μ) (hk : 0 < k) (hp : 0 < p)
    (ha : μ + p ≤ a) (hb : μ ≤ b) :
    SEIRVital.R0 (k * p * (L / μ) / (a - μ)) (a - μ) (b - μ) μ = k * (L / μ) * p / (a * b) ∧
      SEIRVital.endemicS (k * p * (L / μ) / (a - μ)) (a - μ) (b - μ) μ (L / μ) =
        coreEndemic L μ a b k p 0 ∧
      SEIRVital.endemicE (k * p * (L / μ) / (a - μ)) (a - μ) (b - μ) μ (L / μ) =
        coreEndemic L μ a b k p 1 ∧
      SEIRVital.endemicI (k * p * (L / μ) / (a - μ)) (a - μ) (b - μ) μ (L / μ) =
        (a - μ) / p * coreEndemic L μ a b k p 2 := by
  have hσ : 0 < a - μ := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hS : SEIRVital.endemicS (k * p * (L / μ) / (a - μ)) (a - μ) (b - μ) μ (L / μ) =
      a * b / (k * p) := by
    rw [SEIRVital.endemicS, add_sub_cancel, add_sub_cancel]
    field_simp
  have hE : SEIRVital.endemicE (k * p * (L / μ) / (a - μ)) (a - μ) (b - μ) μ (L / μ) =
      μ * (L / μ - a * b / (k * p)) / a := by
    rw [SEIRVital.endemicE, hS, add_sub_cancel]
  refine ⟨?_, hS, hE, ?_⟩
  · rw [SEIRVital.R0, add_sub_cancel, add_sub_cancel]
    field_simp
  · rw [SEIRVital.endemicI, hE, add_sub_cancel]
    simp only [coreEndemic, Matrix.cons_val]
    field_simp

open MathlibExt.Biology.Epidemiology in
-- For `L, μ, k, p > 0`, `μ + p ≤ a`, `μ ≤ b` and `a b < k (L / μ) p`, the state `coreEndemic` is
-- Lyapunov stable for the solutions with positive initial values and attracts them.
private theorem endemic_stable (hL : 0 < L) (hμ : 0 < μ) (hk : 0 < k) (hp : 0 < p)
    (ha : μ + p ≤ a) (hb : μ ≤ b) (hR : a * b < k * (L / μ) * p) :
    (∀ ε > 0, ∃ δ > 0, ∀ x, IsSol L μ a b k p x → (∀ i, 0 < x 0 i) →
      dist (x 0) (coreEndemic L μ a b k p) < δ → ∀ t, 0 ≤ t →
        dist (x t) (coreEndemic L μ a b k p) < ε) ∧
      ∀ x, IsSol L μ a b k p x → (∀ i, 0 < x 0 i) →
        Tendsto x atTop (𝓝 (coreEndemic L μ a b k p)) := by
  have hσ : 0 < a - μ := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hq : 0 < (a - μ) / p := div_pos hσ hp
  obtain ⟨hR0, hS, hE, hI⟩ := seir_constants hL hμ hk hp ha hb
  have hR1 : 1 < SEIRVital.R0 (k * p * (L / μ) / (a - μ)) (a - μ) (b - μ) μ := by
    rw [hR0, one_lt_div (mul_pos ha0 hb0)]
    exact hR
  obtain ⟨hst, hat⟩ := SEIRVital.endemic_globallyAsymptoticallyStable hσ (sub_nonneg.2 hb) hμ
    (div_pos hL hμ) hR1
  rw [hS, hE, hI] at hst hat
  set e := coreEndemic L μ a b k p with he
  -- the change of coordinates and its inverse
  have hto : ∀ y : Fin 3 → ℝ, dist (y 0, y 1, (a - μ) / p * y 2) (e 0, e 1, (a - μ) / p * e 2) ≤
      (1 + (a - μ) / p) * dist y e := fun y => by
    have h0 := dist_le_pi_dist y e 0
    have h1 := dist_le_pi_dist y e 1
    have h2 := dist_le_pi_dist y e 2
    have h3 : dist ((a - μ) / p * y 2) ((a - μ) / p * e 2) = (a - μ) / p * dist (y 2) (e 2) := by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hq]
    have h4 := mul_le_mul_of_nonneg_left h2 hq.le
    have h5 : 0 ≤ dist y e := dist_nonneg
    have h6 := mul_nonneg hq.le h5
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_le (by simp only; linarith) (max_le (by simp only; linarith) ?_)
    simp only
    rw [h3]
    linarith
  have hfrom : ∀ y : Fin 3 → ℝ, dist y e ≤ (1 + ((a - μ) / p)⁻¹) *
      dist (y 0, y 1, (a - μ) / p * y 2) (e 0, e 1, (a - μ) / p * e 2) := fun y => by
    set D := dist (y 0, y 1, (a - μ) / p * y 2) (e 0, e 1, (a - μ) / p * e 2) with hD
    have h5 : 0 ≤ D := dist_nonneg
    have h6 := mul_nonneg (inv_pos.2 hq).le h5
    rw [Prod.dist_eq, Prod.dist_eq] at hD
    have h0 : dist (y 0) (e 0) ≤ D := hD ▸ le_max_left _ _
    have h1 : dist (y 1) (e 1) ≤ D := hD ▸ (le_max_left _ _).trans (le_max_right _ _)
    have h2 : dist ((a - μ) / p * y 2) ((a - μ) / p * e 2) ≤ D :=
      hD ▸ (le_max_right _ _).trans (le_max_right _ _)
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hq] at h2
    have h3 : dist (y 2) (e 2) ≤ ((a - μ) / p)⁻¹ * D := by
      rw [Real.dist_eq, ← div_eq_inv_mul, le_div_iff₀ hq]
      linarith
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta]
      linarith
    · simp only [Fin.mk_one]
      linarith
    · simp only [Fin.reduceFinMk]
      linarith
  refine ⟨fun ε hε => ?_, fun x h h0 => ?_⟩
  · obtain ⟨δ, hδ, hstab⟩ := hst (ε / (1 + ((a - μ) / p)⁻¹)) (by positivity)
    refine ⟨δ / (1 + (a - μ) / p), by positivity, fun x h h0 hd t ht => ?_⟩
    obtain ⟨R, hsol⟩ := h.exists_seir hL hμ hp ha
    have h1 := hstab _ _ _ _ hsol (h0 0) (h0 1) (mul_pos hq (h0 2)) (by
      refine (hto (x 0)).trans_lt ?_
      rw [lt_div_iff₀ (by positivity)] at hd
      linarith) t ht
    refine (hfrom (x t)).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  · obtain ⟨R, hsol⟩ := h.exists_seir hL hμ hp ha
    have h1 := hat _ _ _ _ hsol (h0 0) (h0 1) (mul_pos hq (h0 2))
    rw [tendsto_iff_dist_tendsto_zero] at h1 ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun t => hfrom (x t)) ?_
    simpa using h1.const_mul (1 + ((a - μ) / p)⁻¹)

open MathlibExt.Biology.Epidemiology in
-- For `L, μ, k, p > 0`, `μ + p ≤ a` and `μ ≤ b` there is a solution from every nonnegative state.
private theorem exists_isSol (hL : 0 < L) (hμ : 0 < μ) (hk : 0 < k) (hp : 0 < p)
    (ha : μ + p ≤ a) (hb : μ ≤ b) {y : Fin 3 → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ∃ x, IsSol L μ a b k p x ∧ x 0 = y := by
  have hσ : 0 < a - μ := by linarith
  have hN : 0 < L / μ := div_pos hL hμ
  have hq : 0 < (a - μ) / p := div_pos hσ hp
  obtain ⟨S, E, I, R, h, hS, hE, hI, -, -, -⟩ := SEIRVital.exists_isSolution
    (β := k * p * (L / μ) / (a - μ)) (σ := a - μ) (γ := b - μ) (by positivity) hσ
    (sub_nonneg.2 hb) hμ hN (hy 0) (hy 1) (mul_nonneg hq.le (hy 2)) le_rfl
  refine ⟨fun t => ![S t, E t, p / (a - μ) * I t], fun t ht => hasDerivAt_pi.2 fun i => ?_, ?_⟩
  · fin_cases i
    · refine (h.1 t ht).congr_deriv ?_
      simp only [core, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val]
      field_simp
    · refine (h.2 t ht).congr_deriv ?_
      simp only [core, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring
    · refine ((h.3 t ht).const_mul (p / (a - μ))).congr_deriv ?_
      simp only [core, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring
  · funext i
    fin_cases i
    · exact hS
    · exact hE
    · simp only [Fin.reduceFinMk, Matrix.cons_val, hI]
      field_simp

-- For `μ, k, p, a, b > 0`, a zero of `core` with positive coordinates is `coreEndemic`, and there
-- is one only if `a b < k (L / μ) p`.
private theorem core_eq_zero {z : Fin 3 → ℝ} (hμ : 0 < μ) (hk : 0 < k)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hz : core L μ a b k p z = 0) (hpos : ∀ i, 0 < z i) :
    z = coreEndemic L μ a b k p ∧ a * b < k * (L / μ) * p := by
  have e0 : L - k * z 0 * z 2 - μ * z 0 = 0 := congrFun hz 0
  have e1 : k * z 0 * z 2 - a * z 1 = 0 := congrFun hz 1
  have e2 : p * z 1 - b * z 2 = 0 := congrFun hz 2
  have h2 := hpos 2
  have hS : z 0 = a * b / (k * p) := by
    rw [eq_div_iff (mul_pos hk hp).ne']
    refine mul_right_cancel₀ h2.ne' ?_
    linear_combination p * e1 + a * e2
  have hE : z 1 = μ * (L / μ - a * b / (k * p)) / a := by
    rw [← hS, eq_div_iff ha.ne', mul_sub, mul_div_cancel₀ L hμ.ne']
    linear_combination -e0 - e1
  have hI : z 2 = p * (μ * (L / μ - a * b / (k * p)) / a) / b := by
    rw [← hE, eq_div_iff hb.ne']
    linear_combination -e2
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i
    · exact hS
    · exact hE
    · exact hI
  · have h3 : 0 < L / μ - z 0 := by
      have h4 : L / μ - z 0 = k * z 0 * z 2 / μ := by
        field_simp
        linear_combination e0
      rw [h4]
      have := hpos 0
      positivity
    rw [hS, sub_pos, div_lt_iff₀ (mul_pos hk hp)] at h3
    linarith

private theorem core_coreEndemic (hμ : 0 < μ) (hk : 0 < k) (hp : 0 < p) (ha : 0 < a)
    (hb : 0 < b) : core L μ a b k p (coreEndemic L μ a b k p) = 0 := by
  funext i
  fin_cases i <;> simp only [core, coreEndemic, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] <;>
      field_simp <;> ring

private theorem coreEndemic_pos (hμ : 0 < μ) (hk : 0 < k) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hR : a * b < k * (L / μ) * p) (i : Fin 3) : 0 < coreEndemic L μ a b k p i := by
  have h : 0 < L / μ - a * b / (k * p) := by
    rw [sub_pos, div_lt_iff₀ (mul_pos hk hp)]
    linarith
  fin_cases i <;> simp only [coreEndemic, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> positivity

end Core

/-! ### The model -/

section Model

variable {P : Params}

-- The rate at which exposed hosts leave their compartment.
private def exposedLoss (P : Params) : ℝ := P.mu + P.pi + P.gamma1

-- The rate at which infectious hosts leave their compartment.
private def infectiousLoss (P : Params) : ℝ := P.mu + P.gamma2 + P.d * P.Nh

private theorem isSolution_iff {x : ℝ → State} : P.IsSolution x ↔
    IsSol P.Lambda P.mu (exposedLoss P) (infectiousLoss P) (P.beta * P.Nh) P.pi x := Iff.rfl

private theorem Nh_pos (hP : P.Positive) : 0 < P.Nh := by
  obtain ⟨-, -, h3, h4, h5, -, h7, h8, h9, -⟩ := hP
  refine div_pos (mul_pos h3 ?_) (add_pos h4 h5)
  exact intervalIntegral.intervalIntegral_pos_of_pos_on h8
    (fun s hs => h9 s (Ioo_subset_Icc_self hs)) h7

-- For positive parameters, the rates of the model satisfy the conditions of the first part.
private theorem rates (hP : P.Positive) : 0 < P.Lambda ∧ 0 < P.mu ∧ 0 < P.beta * P.Nh ∧ 0 < P.pi ∧
    P.mu + P.pi ≤ exposedLoss P ∧ P.mu ≤ infectiousLoss P ∧ 0 < exposedLoss P ∧
      0 < infectiousLoss P := by
  have hN := Nh_pos hP
  obtain ⟨h1, h2, -, -, -, -, -, -, -, h10, h11, h12, h13, h14⟩ := hP
  have h15 := mul_pos h14 hN
  refine ⟨h1, h10, mul_pos h2 hN, h11, ?_, ?_, ?_, ?_⟩ <;>
    simp only [exposedLoss, infectiousLoss] <;> linarith

private theorem R0_eq (hP : P.Positive) : P.R0 = P.beta * P.Nh * (P.Lambda / P.mu) * P.pi /
    (exposedLoss P * infectiousLoss P) := by
  obtain ⟨-, hμ, -, -, -, -, ha, hb⟩ := rates hP
  have ha' : P.mu + P.pi + P.gamma1 ≠ 0 := ha.ne'
  have hb' : P.mu + P.gamma2 + P.d * P.Nh ≠ 0 := hb.ne'
  simp only [Params.R0, Params.r0OfNh, exposedLoss, infectiousLoss]
  field_simp

private theorem R0_lt_one_iff (hP : P.Positive) : P.R0 < 1 ↔
    P.beta * P.Nh * (P.Lambda / P.mu) * P.pi < exposedLoss P * infectiousLoss P := by
  obtain ⟨-, -, -, -, -, -, ha, hb⟩ := rates hP
  rw [R0_eq hP, div_lt_one (mul_pos ha hb)]

private theorem one_lt_R0_iff (hP : P.Positive) : 1 < P.R0 ↔
    exposedLoss P * infectiousLoss P < P.beta * P.Nh * (P.Lambda / P.mu) * P.pi := by
  obtain ⟨-, -, -, -, -, -, ha, hb⟩ := rates hP
  rw [R0_eq hP, one_lt_div (mul_pos ha hb)]

private theorem endemic_eq (hP : P.Positive) : P.endemic = coreEndemic P.Lambda P.mu
    (exposedLoss P) (infectiousLoss P) (P.beta * P.Nh) P.pi := by
  obtain ⟨hL, hμ, hk, hp, -, -, ha, hb⟩ := rates hP
  have hI : P.mu * (P.R0 - 1) / (P.beta * P.Nh) = P.pi * (P.mu * (P.Lambda / P.mu -
      exposedLoss P * infectiousLoss P / (P.beta * P.Nh * P.pi)) / exposedLoss P) /
        infectiousLoss P := by
    rw [R0_eq hP]
    set K := P.beta * P.Nh
    field_simp
  have hkI : P.beta * P.Nh * (P.mu * (P.R0 - 1) / (P.beta * P.Nh)) + P.mu = P.mu * P.R0 := by
    rw [mul_div_cancel₀ _ hk.ne']
    ring
  have hR : 0 < P.R0 := by
    rw [R0_eq hP]
    positivity
  funext i
  fin_cases i
  · simp only [Params.endemic, coreEndemic, Fin.zero_eta, Matrix.cons_val_zero]
    rw [hkI, R0_eq hP]
    field_simp
  · simp only [Params.endemic, coreEndemic, Fin.mk_one, Matrix.cons_val_one]
    rw [hI]
    change infectiousLoss P * _ / P.pi = P.mu * _ / exposedLoss P
    field_simp
  · simp only [Params.endemic, coreEndemic, Fin.reduceFinMk, Matrix.cons_val]
    exact hI

private theorem isUniquePositiveEquilibrium (hP : P.Positive) (hR : 1 < P.R0) :
    P.IsUniquePositiveEquilibrium P.endemic := by
  obtain ⟨-, hμ, hk, hp, -, -, ha, hb⟩ := rates hP
  rw [endemic_eq hP]
  exact ⟨core_coreEndemic hμ hk hp ha hb,
    coreEndemic_pos hμ hk hp ha hb ((one_lt_R0_iff hP).1 hR),
    fun z hz hpos => (core_eq_zero hμ hk hp ha hb hz hpos).1⟩

private theorem isGloballyAsymptoticallyStableOn (hP : P.Positive) (hR : P.R0 < 1) :
    P.IsGloballyAsymptoticallyStableOn P.feasibleRegion P.infectionFree := by
  obtain ⟨hL, hμ, hk, hp, h1, h2, -, -⟩ := rates hP
  obtain ⟨C, hC, ρ, hρ, h⟩ := exists_decay hL hμ hk hp h1 h2 ((R0_lt_one_iff hP).1 hR)
  refine ⟨fun ε hε => ⟨ε / C, div_pos hε hC, fun x hx h0 hd t ht => ?_⟩, fun x hx h0 => ?_⟩
  · refine (h x hx h0.1 h0.2 t ht).trans_lt ?_
    rw [lt_div_iff₀ hC] at hd
    have h3 : Real.exp (-(ρ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hρ.le ht
      linarith)
    have h4 := mul_le_of_le_one_right (mul_nonneg hC.le
      (dist_nonneg (x := x 0) (y := ![P.Lambda / P.mu, 0, 0]))) h3
    refine h4.trans_lt ?_
    rw [mul_comm]
    exact hd
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) ((eventually_ge_atTop 0).mono fun t ht => h x hx h0.1 h0.2 t ht) ?_)
    have h3 : Tendsto (fun t : ℝ => Real.exp (-(ρ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ)
    simpa using h3.const_mul (C * dist (x 0) ![P.Lambda / P.mu, 0, 0])

private theorem isLocallyAsymptoticallyStableOn_endemic (hP : P.Positive) (hR : 1 < P.R0) :
    P.IsLocallyAsymptoticallyStableOn P.feasibleRegion P.endemic := by
  obtain ⟨hL, hμ, hk, hp, h1, h2, ha, hb⟩ := rates hP
  have hR' := (one_lt_R0_iff hP).1 hR
  obtain ⟨hst, hat⟩ := endemic_stable hL hμ hk hp h1 h2 hR'
  have hpos := coreEndemic_pos hμ hk hp ha hb hR'
  rw [endemic_eq hP]
  set e := coreEndemic P.Lambda P.mu (exposedLoss P) (infectiousLoss P) (P.beta * P.Nh) P.pi
  -- states close to the endemic state are positive
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ y : Fin 3 → ℝ, dist y e < r → ∀ i, 0 < y i := by
    refine ⟨min (e 0) (min (e 1) (e 2)), lt_min (hpos 0) (lt_min (hpos 1) (hpos 2)),
      fun y hy i => ?_⟩
    have h3 : dist (y i) (e i) < e i := by
      refine ((dist_le_pi_dist y e i).trans_lt hy).trans_le ?_
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    rw [Real.dist_eq, abs_lt] at h3
    linarith
  refine ⟨fun ε hε => ?_, r, hr, fun x hx _ hd => hat x hx (hball _ hd)⟩
  obtain ⟨δ, hδ, h3⟩ := hst ε hε
  exact ⟨min δ r, lt_min hδ hr, fun x hx _ hd => h3 x hx (hball _ (hd.trans_le (min_le_right _ _)))
    (hd.trans_le (min_le_left _ _))⟩

private theorem isUnstableOn (hP : P.Positive) (hR : 1 < P.R0) :
    P.IsUnstableOn P.feasibleRegion P.infectionFree := by
  obtain ⟨hL, hμ, hk, hp, h1, h2, ha, hb⟩ := rates hP
  have hR' := (one_lt_R0_iff hP).1 hR
  obtain ⟨-, hat⟩ := endemic_stable hL hμ hk hp h1 h2 hR'
  have hpos := coreEndemic_pos hμ hk hp ha hb hR'
  set e := coreEndemic P.Lambda P.mu (exposedLoss P) (infectiousLoss P) (P.beta * P.Nh) P.pi
  have hN : 0 < P.Lambda / P.mu := div_pos hL hμ
  intro hst
  obtain ⟨δ, hδ, h3⟩ := hst (e 2 / 2) (half_pos (hpos 2))
  -- a small infection near the infection-free state
  let η := min (δ / 4) (P.Lambda / P.mu / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ δ / 4 := min_le_left _ _
  have hη2 : η ≤ P.Lambda / P.mu / 4 := min_le_right _ _
  let y : Fin 3 → ℝ := ![P.Lambda / P.mu - 2 * η, η, η]
  have hy : ∀ i, 0 < y i := fun i => by
    fin_cases i
    · simp only [y, Fin.zero_eta, Matrix.cons_val_zero]
      linarith
    · exact hη
    · exact hη
  obtain ⟨x, hx, hx0⟩ := exists_isSol hL hμ hk hp h1 h2 fun i => (hy i).le
  have hfeas : x 0 ∈ P.feasibleRegion := by
    rw [hx0]
    refine ⟨fun i => (hy i).le, ?_⟩
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hclose : dist (x 0) P.infectionFree < δ := by
    rw [hx0]
    refine (dist_pi_lt_iff hδ).2 fun i => ?_
    fin_cases i
    · simp only [y, Params.infectionFree, Fin.zero_eta, Matrix.cons_val_zero, Real.dist_eq]
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      linarith
    · change |η - 0| < δ
      rw [sub_zero, abs_of_pos hη]
      linarith
    · change |η - 0| < δ
      rw [sub_zero, abs_of_pos hη]
      linarith
  have hlim : Tendsto (fun t => x t 2) atTop (𝓝 (e 2)) :=
    ((continuous_apply 2).tendsto e).comp (hat x hx fun i => by
      rw [hx0]
      exact hy i)
  have h4 : ∀ t, 0 ≤ t → x t 2 ≤ e 2 / 2 := fun t ht => by
    have h5 := (dist_le_pi_dist (x t) P.infectionFree 2).trans_lt (h3 x hx hfeas hclose t ht)
    simp only [Params.infectionFree, Matrix.cons_val, Real.dist_eq, sub_zero] at h5
    exact (le_abs_self _).trans h5.le
  have h5 := le_of_tendsto hlim ((eventually_ge_atTop 0).mono h4)
  linarith [hpos 2]

end Model

/-- **Viral-load-weighted SEI model and its threshold dynamics.** Let the within-host infected-cell
trajectory $U^*$ be integrable and positive on an infectious window $[d_1, d_2]$ with
$0 \le d_1 < d_2$, and set $N_h = \alpha \int_{d_1}^{d_2} U^*(s)\,ds / (y + \mu_v)$. For positive
parameters, the model
$\dot S = \Lambda - \beta N_h S I - \mu S$, $\dot E = \beta N_h S I - (\mu + \pi + \gamma_1) E$,
$\dot I = \pi E - (\mu + \gamma_2 + d N_h) I$ satisfies:

* $N_h > 0$, and every solution with positive initial populations stays positive;
* $\Omega = \{(S, E, I) \in \mathbb{R}^3_+ : S + E + I \le \Lambda/\mu\}$ is positively
  invariant and attracts every nonnegative solution;
* with $R_0 = \beta N_h \Lambda \pi / (\mu(\mu + \pi + \gamma_1)(\mu + \gamma_2 + d N_h))$, the
  infection-free equilibrium $(\Lambda/\mu, 0, 0)$ is globally asymptotically stable in $\Omega$
  when $R_0 < 1$;
* when $R_0 > 1$ it is unstable, and the endemic equilibrium with
  $I^* = \mu(R_0 - 1)/(\beta N_h)$, $E^* = (\mu + \gamma_2 + d N_h) I^*/\pi$ and
  $S^* = \Lambda/(\beta N_h I^* + \mu)$ is the unique positive equilibrium;
* varying $\beta$ gives a forward transcritical bifurcation at $R_0 = 1$
  (`HasForwardTranscriticalBifurcation`);
* the within-host model enters the field and $R_0$ only through $N_h$; $R_0$ is strictly
  increasing in $N_h$; faster immune clearance $y$ of virions lowers $N_h$ and $R_0$; and so does a
  smaller infected-cell trajectory $U^*$, the route by which faster clearance of infected cells
  acts. The effect of the infected-cell clearance rate $x$ of the within-host model on $U^*$ is
  not stated.

The source shows the effect of the two clearance rates only in simulations (Section 2.6.3,
Figures 9–10); the monotonicity in $N_h$ stated here follows from (2.17) and (2.26). For
$R_0 > 1$ the source proves local stability of the endemic equilibrium only under an extra
Routh–Hurwitz condition (Theorem 6), so the statement claims that stability only near the
threshold, as in Theorem 8.

Source: B. Chhetri and K. K. V. Dasu, "Stability and bifurcation analysis of a nested multi-scale
model for COVID-19 viral infection", *Computational and Mathematical Biophysics* 12 (2024),
20240006, https://doi.org/10.1515/cmb-2024-0006;
arXiv:2108.12150v1, Section 2.1 (eqs. (2.17)–(2.20)), Lemmas 1–2, Section 2.3 (eq. (2.26),
Theorems 3, 5 and 6), Section 2.4 (Theorem 8) and Section 2.6.3 (Figures 9–10). -/
theorem viralLoadWeightedSEI_threshold_dynamics (P : Params) (hP : P.Positive) :
    0 < P.Nh ∧
      (∀ x, P.IsSolution x → PositiveState (x 0) →
        ∀ t, 0 ≤ t → PositiveState (x t)) ∧
      P.IsPositivelyInvariant P.feasibleRegion ∧ P.FeasibleRegionAttracts ∧
      P.IsEquilibrium P.infectionFree ∧
      (P.R0 < 1 →
        P.IsGloballyAsymptoticallyStableOn P.feasibleRegion P.infectionFree) ∧
      (1 < P.R0 →
        P.IsUnstableOn P.feasibleRegion P.infectionFree ∧
          P.IsUniquePositiveEquilibrium P.endemic) ∧
      P.HasForwardTranscriticalBifurcation ∧
      (∀ Q : Params, P.SameBetweenHost Q → Q.Nh = P.Nh → Q.field = P.field ∧ Q.R0 = P.R0) ∧
      StrictMonoOn P.r0OfNh (Ioi 0) ∧
      (∀ y₁ y₂, 0 < y₁ → y₁ < y₂ →
        (P.withClearance y₂).Nh < (P.withClearance y₁).Nh ∧
          (P.withClearance y₂).R0 < (P.withClearance y₁).R0) ∧
      ∀ U : ℝ → ℝ, IntervalIntegrable U volume P.d1 P.d2 →
        (∀ s ∈ Icc P.d1 P.d2, 0 < U s ∧ U s < P.Ustar s) →
          (P.withUstar U).Nh < P.Nh ∧ (P.withUstar U).R0 < P.R0 := by
  obtain ⟨hL, hμ, hk, hp, h1, h2, ha, hb⟩ := rates hP
  have hN := Nh_pos hP
  have hNL : 0 < P.Lambda / P.mu := div_pos hL hμ
  -- the reproduction number increases with the viral load
  have hmono : StrictMonoOn P.r0OfNh (Ioi 0) := by
    intro m hm n hn hmn
    have hm' : (0 : ℝ) < m := hm
    have hn' : (0 : ℝ) < n := hn
    obtain ⟨-, hβ, -, -, -, -, -, -, -, -, -, h12, h13, h14⟩ := hP
    have hc : 0 < P.mu + P.gamma2 := by linarith
    have hK : 0 < P.beta * P.Lambda * P.pi := by positivity
    have hA : 0 < P.mu * (P.mu + P.pi + P.gamma1) := by positivity
    simp only [Params.r0OfNh]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 < (n - m) * (P.beta * P.Lambda * P.pi * (P.mu * (P.mu + P.pi + P.gamma1)) *
        (P.mu + P.gamma2)) := mul_pos (sub_pos.2 hmn) (by positivity)
    nlinarith
  have hbeta : ∀ β, 0 < β → (P.withBeta β).Positive := fun β hβ => by
    obtain ⟨h1, -, h⟩ := hP
    exact ⟨h1, hβ, h⟩
  have hcrit : 0 < P.betaCritical := by
    have h3 : 0 < P.mu + P.pi + P.gamma1 := ha
    have h4 : 0 < P.mu + P.gamma2 + P.d * P.Nh := hb
    simp only [Params.betaCritical]
    positivity
  have hRbeta : ∀ β, (P.withBeta β).R0 = β / P.betaCritical := fun β => by
    have h3 : P.mu + P.pi + P.gamma1 ≠ 0 := ha.ne'
    have h4 : P.mu + P.gamma2 + P.d * P.Nh ≠ 0 := hb.ne'
    change β * P.Nh * P.Lambda * P.pi / (P.mu * (P.mu + P.pi + P.gamma1) *
      (P.mu + P.gamma2 + P.d * P.Nh)) = _
    simp only [Params.betaCritical]
    field_simp
  refine ⟨hN, fun x hx h0 t ht i => IsSol.pos hx hL.le hμ hk.le hp.le h1 h2 h0 ht i,
    fun x hx h0 t ht => ⟨IsSol.nonneg hx hL.le hk.le hp.le h0.1 ht, ?_⟩, fun x hx h0 ε hε => ?_, ?_,
    isGloballyAsymptoticallyStableOn hP, fun hR => ⟨isUnstableOn hP hR,
      isUniquePositiveEquilibrium hP hR⟩, ⟨hcrit, ?_, ?_, fun β hβ hβc => ⟨?_, fun z hz hpos => ?_⟩,
      1, one_pos, fun β hβ _ => ?_⟩, ?_, hmono, fun y₁ y₂ hy₁ hy => ?_, fun U hU hUs => ?_⟩
  · -- invariance of the feasible region
    have h3 := IsSol.total_le hx hL.le hμ hk.le hp.le h1 h2 h0.1 ht
    have h4 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h0.2) (Real.exp_pos (-(P.mu * t))).le
    linarith
  · -- attraction
    have h3 : Tendsto (fun t : ℝ => (x 0 0 + x 0 1 + x 0 2 - P.Lambda / P.mu) *
        Real.exp (-(P.mu * t))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun t : ℝ => Real.exp (-(P.mu * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
      simpa using h4.const_mul (x 0 0 + x 0 1 + x 0 2 - P.Lambda / P.mu)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h3.eventually_lt_const hε)
    refine ⟨max T 0, le_max_right _ _, fun t ht => ?_⟩
    have h5 := IsSol.total_le hx hL.le hμ hk.le hp.le h1 h2 h0 ((le_max_right _ _).trans ht)
    have h6 := hT t ((le_max_left _ _).trans ht)
    linarith
  · -- the infection-free equilibrium
    change core _ _ _ _ _ _ _ = 0
    funext i
    fin_cases i <;> simp [core, Params.infectionFree, mul_div_cancel₀ _ hμ.ne']
  · rw [hRbeta, div_self hcrit.ne']
  · -- the two equilibria meet
    have h3 : (P.withBeta P.betaCritical).R0 = 1 := by rw [hRbeta, div_self hcrit.ne']
    simp only [Params.endemic, h3, sub_self, mul_zero, zero_div, zero_add]
    rfl
  · have h3 := isGloballyAsymptoticallyStableOn (hbeta β hβ) (by
      rw [hRbeta, div_lt_one hcrit]
      exact hβc)
    exact ⟨h3.1, 1, one_pos, fun x hx h0 _ => h3.2 x hx h0⟩
  · obtain ⟨-, hμ', hk', hp', -, -, ha', hb'⟩ := rates (hbeta β hβ)
    have h3 := (one_lt_R0_iff (hbeta β hβ)).2 (core_eq_zero hμ' hk' hp' ha' hb' hz hpos).2
    rw [hRbeta, one_lt_div hcrit] at h3
    exact lt_asymm h3 hβc
  · have hβ0 := hcrit.trans hβ
    have h3 : 1 < (P.withBeta β).R0 := by
      rw [hRbeta, one_lt_div hcrit]
      exact hβ
    exact ⟨isUnstableOn (hbeta β hβ0) h3, isUniquePositiveEquilibrium (hbeta β hβ0) h3,
      isLocallyAsymptoticallyStableOn_endemic (hbeta β hβ0) h3⟩
  · rintro Q ⟨q1, q2, q3, q4, q5, q6, q7⟩ hQ
    refine ⟨funext fun x => ?_, ?_⟩
    · simp only [Params.field, q1, q2, q3, q4, q5, q6, q7, hQ]
    · simp only [Params.R0, Params.r0OfNh, q1, q2, q3, q4, q5, q6, q7, hQ]
  · -- faster clearance of virions
    obtain ⟨-, -, h3, -, h5, -, h7, h8, h9, -⟩ := hP
    have hint : 0 < ∫ s in P.d1..P.d2, P.Ustar s :=
      intervalIntegral.intervalIntegral_pos_of_pos_on h8
        (fun s hs => h9 s (Ioo_subset_Icc_self hs)) h7
    have hlt : (P.withClearance y₂).Nh < (P.withClearance y₁).Nh := by
      change P.alpha * (∫ s in P.d1..P.d2, P.Ustar s) / (y₂ + P.muV) <
        P.alpha * (∫ s in P.d1..P.d2, P.Ustar s) / (y₁ + P.muV)
      exact div_lt_div_of_pos_left (mul_pos h3 hint) (by linarith) (by linarith)
    refine ⟨hlt, hmono ?_ ?_ hlt⟩
    · exact div_pos (mul_pos h3 hint) (add_pos (hy₁.trans hy) h5)
    · exact div_pos (mul_pos h3 hint) (add_pos hy₁ h5)
  · -- a smaller infected-cell trajectory
    obtain ⟨-, -, h3, h4, h5, -, h7, h8, -⟩ := hP
    have hU0 : 0 < ∫ s in P.d1..P.d2, U s :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hU
        (fun s hs => (hUs s (Ioo_subset_Icc_self hs)).1) h7
    have hUlt : ∫ s in P.d1..P.d2, U s < ∫ s in P.d1..P.d2, P.Ustar s := by
      rw [← sub_pos, ← intervalIntegral.integral_sub h8 hU]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on (h8.sub hU)
        (fun s hs => sub_pos.2 (hUs s (Ioo_subset_Icc_self hs)).2) h7
    have hlt : (P.withUstar U).Nh < P.Nh :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hUlt h3) (add_pos h4 h5)
    exact ⟨hlt, hmono (div_pos (mul_pos h3 hU0) (add_pos h4 h5)) hN hlt⟩


end

end WantedExt.Biology.ViralLoadWeightedSEIThresholdsWanted
