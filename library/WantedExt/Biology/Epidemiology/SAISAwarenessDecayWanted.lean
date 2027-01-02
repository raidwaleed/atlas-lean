/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SAISRegularNetwork
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Global stability of SAIS with awareness decay

The target statement for the mean-field SAIS model on regular random networks with a positive
awareness decay rate: its equilibria and their global stability on the state triangle.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SAISAwarenessDecay

open Domains.Biology.Epidemiology.SAISRegularNetwork
open MathlibExt.Analysis.ODE.PlanarFlowStability

/-- **Global stability of SAIS with awareness decay.** On a $k$-regular random network,
individuals are susceptible, aware or infectious, with fractions $s$, $a$ and $i = 1 - s - a$.
Infectious individuals recover at rate $\delta$; susceptibles are infected at per-node rate
$\beta$ and become aware at rate $\kappa$, through contact with infectious neighbours; aware
individuals are infected at the reduced rate $\beta_a < \beta$ and lose awareness at rate
$\delta_a > 0$, where $\beta, \beta_a, \kappa, \delta > 0$. The mean-field system is

$$
\dot s = (1 - s - a)\bigl(\delta - (\kappa + \beta) s\bigr) + \delta_a a, \qquad
\dot a = (1 - s - a)(\kappa s - \beta_a a) - \delta_a a.
$$

The system lives on the triangle $R = \{s, a \ge 0,\ s + a \le 1\}$, whose edge
$L = \{s + a = 1\}$ consists of disease-free states. With awareness decay, the only equilibrium
on $L$ is the fully susceptible state $(1, 0)$, the disease-free equilibrium. If $\delta < \beta$,
there is a unique equilibrium in the interior of $R$, and it is globally asymptotically stable; if
$\delta > \beta$, the disease-free equilibrium is the only equilibrium in $R$ and is globally
asymptotically stable. The threshold is the classical $\beta = \delta$, independent of the
awareness parameters, however small $\delta_a$ is.

Reading global asymptotic stability for $\delta < \beta$ on $R \setminus L$, the states with
infectious individuals, is introduced here; the page does not name the set of initial states.
Global asymptotic stability on a set $D$ means Lyapunov stability relative to $D$, existence
from every state of $D$ of a solution on $[0, \infty)$ that stays in $D$, and convergence to the
equilibrium of every such solution.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/global-stability-of-sx1-xn-epidemic-models/`
`compartmental-models-of-transmission-and-control/awareness-decay-in-sais-epidemics/`
`global-stability-of-sais-with-awareness-decay.md`, which credits [D. Juher, I. Z. Kiss and
J. Saldana, *Analysis of an epidemic model with awareness decay on regular random networks*
(Section 5, Theorem 5.7)][juher2014analysis] (not read; unverified). -/
theorem_wanted globalStability_of_awarenessDecay {β βa κ δ δa : ℝ} (hβ : 0 < β) (hβa : 0 < βa)
    (hκ : 0 < κ) (hδ : 0 < δ) (hδa : 0 < δa) (hβaβ : βa < β) :
    let f := field β βa κ δ δa hβ hβa hκ hδ hδa hβaβ
    (∀ p ∈ diseaseFreeEdge, f p = 0 ↔ p = (1, 0)) ∧
    (δ < β → ∃ e ∈ interior triangle, f e = 0 ∧ (∀ q ∈ interior triangle, f q = 0 → q = e) ∧
      IsGloballyAsymptoticallyStable f (triangle \ diseaseFreeEdge) e) ∧
    (β < δ → (∀ q ∈ triangle, f q = 0 → q = (1, 0)) ∧
      IsGloballyAsymptoticallyStable f triangle (1, 0))

end WantedExt.Biology.Epidemiology.SAISAwarenessDecay
