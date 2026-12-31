/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Critical vaccination rate in an SVEIAHR model with a leaky vaccine

The compartments `S, V, E, I, A, H, R` (susceptible, vaccinated, exposed, symptomatic,
asymptomatic, hospitalized, recovered) are the coordinates `0, …, 6` of a state in `Fin 7 → ℝ`.
The target states the invariance of the region `{N ≤ Λ/μ}` of the nonnegative orthant, the
threshold behaviour at the disease-free equilibrium, the monotonicity and limit of the
reproduction number `𝓡₀(v)` in the vaccination rate `v`, and the critical vaccination rate `v*`.
-/

public section

namespace WantedExt.Biology.Epidemiology.SVEIAHRCriticalVaccination

open Domains.Biology.Ecology.ConsumerResourceInvasion (IsLocallyAsymptoticallyStableOn)
open Filter Set
open scoped Topology

/-- **Critical vaccination rate in an SVEIAHR model with a leaky vaccine.** Take recruitment
$\Lambda > 0$ with vaccinated fraction $p \in [0, 1]$, waning rate $\eta \ge 0$, natural death
rate $\mu > 0$, transmission rate $b > 0$ with infectiousness weights
$\omega_A, \omega_I, \omega_H > 0$, vaccine efficacy $\varepsilon \in [0, 1]$, rates
$\sigma, \gamma, \lambda, \tau > 0$, disease death rate $\delta \ge 0$ and fractions
$\psi, \kappa, \phi \in [0, 1]$. For a vaccination rate $v \ge 0$ the model is
$$\begin{aligned}
\dot S &= (1-p)\Lambda + \eta R - (\beta_S + \mu + v) S, & \dot A &= \sigma(1-\psi) E - g_5 A,\\
\dot V &= p\Lambda + v S - (\beta_V + \mu) V, & \dot H &= \gamma(1-\kappa) I - g_6 H,\\
\dot E &= \beta_S S + \beta_V V - g_3 E, &
  \dot R &= \gamma\kappa I + \lambda\phi A + \tau H - (\eta + \mu) R,\\
\dot I &= \sigma\psi E + \lambda(1-\phi) A - g_4 I, & &
\end{aligned}$$
with $N$ the sum of the compartments, $\beta_S = b(\omega_A A + \omega_I I + \omega_H H)/N$,
$\beta_V = (1-\varepsilon)\beta_S$, $g_3 = \sigma + \mu$, $g_4 = \gamma + \mu + \delta$,
$g_5 = \lambda + \mu$, $g_6 = \tau + \mu + \delta$. The disease-free equilibrium has
$S^0 = (1-p)\Lambda/(\mu + v)$ and $V^0 = \Lambda(p(\mu + v) + v(1-p))/((\mu + v)\mu)$, and
$$\mathcal{R}_0(v) = \mathcal{R}_0 \cdot \frac{\mu(1-p) + (1-\varepsilon)(p\mu + v)}{\mu + v},
\qquad \mathcal{R}_0 = \frac{b\sigma\,(G_1 G_2 + G_3)}{g_3 g_4 g_5 g_6},$$
with $G_1 = \lambda(1-\phi)(1-\psi) + g_5\psi$, $G_2 = g_6\omega_I + \gamma(1-\kappa)\omega_H$,
$G_3 = g_4 g_6 (1-\psi)\omega_A$, and $\varepsilon^* = 1 - 1/\mathcal{R}_0$. Then:

0. for every $v \ge 0$ the region $\{x \ge 0 : N \le \Lambda/\mu\}$ is positively invariant;
1. for every $v \ge 0$: if $\mathcal{R}_0(v) < 1$ the disease-free equilibrium is locally
   asymptotically stable; if $\mathcal{R}_0(v) > 1$ there is exactly one endemic equilibrium
   (nonnegative, with $E > 0$);
2. $\mathcal{R}_0(v)$ is strictly decreasing on $v \ge 0$ when $\varepsilon > 0$ and $p < 1$, and
   constant when $\varepsilon = 0$ or $p = 1$; it tends to $(1-\varepsilon)\mathcal{R}_0$ as
   $v \to \infty$; and elimination by vaccination ($\mathcal{R}_0(v) < 1$ for some $v \ge 0$) is
   possible only if $\varepsilon > \varepsilon^*$;
3. if $\mathcal{R}_0 > 1$, $\mathcal{R}_0(1 - \varepsilon p) > 1$ and $\varepsilon > \varepsilon^*$,
   then the critical vaccination rate
   $v^* = \mu[(1 - \varepsilon p)\mathcal{R}_0 - 1]/((\varepsilon - \varepsilon^*)\mathcal{R}_0)$
   is positive, $\mathcal{R}_0(v^*) = 1$, and for $v \ge 0$, $\mathcal{R}_0(v) < 1$ exactly when
   $v > v^*$ and $\mathcal{R}_0(v) > 1$ exactly when $v < v^*$.

Local asymptotic stability is `IsLocallyAsymptoticallyStableOn` relative to all states.

Source: M. L. Diagne, H. Rwezaura, S. Y. Tchoumi and J. M. Tchuenche, *A mathematical model of
COVID-19 with vaccination and treatment*, Computational and Mathematical Methods in Medicine
2021 (2021), 1250129, Sections 2–3 (not read; unverified). -/
theorem_wanted sveiahr_criticalVaccinationRate
    (Λ p η μ b ωA ωI ωH ε σ ψ γ κ δ ℓ φ τ : ℝ)
    (hΛ : 0 < Λ) (hp : p ∈ Icc (0 : ℝ) 1) (hη : 0 ≤ η) (hμ : 0 < μ) (hb : 0 < b)
    (hωA : 0 < ωA) (hωI : 0 < ωI) (hωH : 0 < ωH) (hε : ε ∈ Icc (0 : ℝ) 1) (hσ : 0 < σ)
    (hψ : ψ ∈ Icc (0 : ℝ) 1) (hγ : 0 < γ) (hκ : κ ∈ Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hℓ : 0 < ℓ)
    (hφ : φ ∈ Icc (0 : ℝ) 1) (hτ : 0 < τ) :
    let g3 := σ + μ
    let g4 := γ + μ + δ
    let g5 := ℓ + μ
    let g6 := τ + μ + δ
    let F : ℝ → (Fin 7 → ℝ) → Fin 7 → ℝ := fun v x =>
      let βS := b * (ωA * x 4 + ωI * x 3 + ωH * x 5) / ∑ i, x i
      let βV := (1 - ε) * βS
      ![(1 - p) * Λ + η * x 6 - (βS + μ + v) * x 0,
        p * Λ + v * x 0 - (βV + μ) * x 1,
        βS * x 0 + βV * x 1 - g3 * x 2,
        σ * ψ * x 2 + ℓ * (1 - φ) * x 4 - g4 * x 3,
        σ * (1 - ψ) * x 2 - g5 * x 4,
        γ * (1 - κ) * x 3 - g6 * x 5,
        γ * κ * x 3 + ℓ * φ * x 4 + τ * x 5 - (η + μ) * x 6]
    let dfe : ℝ → Fin 7 → ℝ := fun v =>
      ![(1 - p) * Λ / (μ + v), Λ * (p * (μ + v) + v * (1 - p)) / ((μ + v) * μ), 0, 0, 0, 0, 0]
    let G1 := ℓ * (1 - φ) * (1 - ψ) + g5 * ψ
    let G2 := g6 * ωI + γ * (1 - κ) * ωH
    let G3 := g4 * g6 * (1 - ψ) * ωA
    let R0 := b * σ * (G1 * G2 + G3) / (g3 * g4 * g5 * g6)
    let R0v : ℝ → ℝ := fun v => R0 * (μ * (1 - p) + (1 - ε) * (p * μ + v)) / (μ + v)
    let Ω : Set (Fin 7 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ Λ / μ}
    let εstar := 1 - 1 / R0
    (∀ v, 0 ≤ v → ∀ u : ℝ → Fin 7 → ℝ, (∀ t, 0 ≤ t → HasDerivAt u (F v (u t)) t) →
      u 0 ∈ Ω → ∀ t, 0 ≤ t → u t ∈ Ω) ∧
    (∀ v, 0 ≤ v →
      (R0v v < 1 → IsLocallyAsymptoticallyStableOn (F v) univ (dfe v)) ∧
      (1 < R0v v → ∃! x : Fin 7 → ℝ, (∀ i, 0 ≤ x i) ∧ 0 < x 2 ∧ F v x = 0)) ∧
    ((0 < ε → p < 1 → StrictAntiOn R0v (Ici 0)) ∧
      ((ε = 0 ∨ p = 1) → ∀ v w, 0 ≤ v → 0 ≤ w → R0v v = R0v w) ∧
      Tendsto R0v atTop (𝓝 ((1 - ε) * R0)) ∧
      (∀ v, 0 ≤ v → R0v v < 1 → εstar < ε)) ∧
    (1 < R0 → 1 < R0 * (1 - ε * p) → εstar < ε →
      let vstar := μ * ((1 - ε * p) * R0 - 1) / ((ε - εstar) * R0)
      0 < vstar ∧ R0v vstar = 1 ∧
        ∀ v, 0 ≤ v → ((R0v v < 1 ↔ vstar < v) ∧ (1 < R0v v ↔ v < vstar)))

end WantedExt.Biology.Epidemiology.SVEIAHRCriticalVaccination
