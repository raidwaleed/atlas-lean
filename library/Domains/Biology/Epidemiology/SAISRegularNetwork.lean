/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Mean-field SAIS dynamics on regular random networks

Individuals on a regular random network are susceptible, aware or infectious, with fractions `s`,
`a` and `i = 1 - s - a`. The mean-field system for `(s, a)` (`field`) lives on the triangle `R`
(`triangle`), whose edge `L = {s + a = 1}` holds the disease-free states (`diseaseFreeEdge`).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SAISRegularNetwork

/-- **Mean-field SAIS dynamics on a regular random network.** On a $k$-regular random network,
individuals are susceptible, aware or infectious, with fractions $s$, $a$ and $i = 1 - s - a$.
Infectious individuals recover at rate $\delta$. Susceptibles are infected at per-node rate
$\beta$, and they become aware at rate $\kappa$, through contact with infectious neighbours. Aware
individuals are infected at the reduced rate $\beta_a$ and lose awareness at rate $\delta_a$. The
mean-field system is

$$
\dot s = (1 - s - a)\bigl(\delta - (\kappa + \beta) s\bigr) + \delta_a a, \qquad
\dot a = (1 - s - a)(\kappa s - \beta_a a) - \delta_a a.
$$

This is its vector field $(s, a) \mapsto (\dot s, \dot a)$. The definition takes the page's
rate hypotheses, $\beta, \beta_a, \kappa, \delta, \delta_a > 0$ with $\beta_a < \beta$, as
arguments; the formula does not use them.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/global-stability-of-sx1-xn-epidemic-models/`
`compartmental-models-of-transmission-and-control/awareness-decay-in-sais-epidemics/`
`global-stability-of-sais-with-awareness-decay.md`, which credits [D. Juher, I. Z. Kiss and
J. Saldana, *Analysis of an epidemic model with awareness decay on regular random networks*
(Sections 2–5, mean-field system)][juher2014analysis] (not read; unverified). -/
def field (β βa κ δ δa : ℝ) (_hβ : 0 < β) (_hβa : 0 < βa) (_hκ : 0 < κ) (_hδ : 0 < δ)
    (_hδa : 0 < δa) (_hβaβ : βa < β) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p.1 - p.2) * (δ - (κ + β) * p.1) + δa * p.2,
    (1 - p.1 - p.2) * (κ * p.1 - βa * p.2) - δa * p.2)

/-- **State triangle of the SAIS model.** The triangle
$R = \{(s, a) : s \ge 0,\ a \ge 0,\ s + a \le 1\}$ of the fractions $s$ of susceptible and $a$
of aware individuals.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/global-stability-of-sx1-xn-epidemic-models/`
`compartmental-models-of-transmission-and-control/awareness-decay-in-sais-epidemics/`
`global-stability-of-sais-with-awareness-decay.md`, which credits [D. Juher, I. Z. Kiss and
J. Saldana, *Analysis of an epidemic model with awareness decay on regular random networks*
(Sections 2–5, mean-field system)][juher2014analysis] (not read; unverified). -/
def triangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- **Disease-free edge of the SAIS triangle.** The edge $L = \{(s, a) \in R : s + a = 1\}$ of
the state triangle $R$: the states with no infectious individuals, $i = 1 - s - a = 0$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/global-stability-of-sx1-xn-epidemic-models/`
`compartmental-models-of-transmission-and-control/awareness-decay-in-sais-epidemics/`
`global-stability-of-sais-with-awareness-decay.md`, which credits [D. Juher, I. Z. Kiss and
J. Saldana, *Analysis of an epidemic model with awareness decay on regular random networks*
(Sections 2–5, mean-field system)][juher2014analysis] (not read; unverified). -/
def diseaseFreeEdge : Set (ℝ × ℝ) := {p ∈ triangle | p.1 + p.2 = 1}

end Domains.Biology.Epidemiology.SAISRegularNetwork
