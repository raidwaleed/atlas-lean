/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.DelayedStandardIncidenceMalaria
public import MathlibExt.Dynamics.DelayEquilibriumStability

/-!
# Stability of the disease-free equilibrium of the delayed malaria model

`WantedExt.Biology.Epidemiology.DelayedStandardIncidenceMalariaWanted.diseaseFree_threshold`
states the page's threshold for the delayed host–vector malaria model with standard incidence:
for every delay, the disease-free equilibrium is locally asymptotically stable when the basic
reproduction number is below `1` and unstable when it is above `1`. The model, its solutions and
its basic reproduction number are those of `Domains.Biology.Epidemiology.DelayedMalaria`, the
disease-free equilibrium is
`Domains.Biology.Epidemiology.DelayedStandardIncidenceMalaria.diseaseFree`, and stability is
that of `MathlibExt.Dynamics.DelayEquilibriumStability`.
-/

public section

namespace WantedExt.Biology.Epidemiology.DelayedStandardIncidenceMalariaWanted

open Domains.Biology.Epidemiology.DelayedMalaria
open Domains.Biology.Epidemiology.DelayedStandardIncidenceMalaria
open MathlibExt.Dynamics.DelayEquilibriumStability

/-- **Local stability of the disease-free equilibrium.** For parameters of the delayed malaria
model with standard incidence (`DelayedMalaria.Parameters`: recruitment rates
$b = \beta_h, a = \beta_v > 0$, death rates $m = \mu_h, n = \mu_v > 0$, infection rates
$c = C_{vh}, k = C_{hv} > 0$ and an incubation delay $\tau \ge 0$), let
$R_0 = \sqrt{c k b / (m^2 n)}$ (`DelayedMalaria.Parameters.R₀`). The repository page states
that, for every $\tau \ge 0$, the disease-free equilibrium $E^0 = (b/m, 0, a/n, 0)$
(`diseaseFree`) is locally asymptotically stable if $R_0 < 1$ and unstable if $R_0 > 1$.

The solutions are the paths $t \mapsto (S_h, I_h, S_v, I_v)(t)$ that solve the model for some
history (`DelayedMalaria.Parameters.Solution`): from time $-\tau$ on they are continuous and
nonnegative with $S_v + I_v > 0$, they agree with the history on $[-\tau, 0]$, and they have the
model's right derivative at every $t \ge 0$. A path's past is $\delta$-close to $E^0$ when each
of its four components is within $\delta$ of the matching component of $E^0$ at every
$s \le 0$. $E^0$ is Lyapunov stable when for every $\varepsilon > 0$ there is $\delta > 0$ such
that every solution whose past is $\delta$-close to $E^0$ stays within $\varepsilon$ of it,
component by component, at every $t \ge 0$. Local asymptotic stability is Lyapunov stability
together with the convergence to $E^0$ of every solution whose past is close enough to $E^0$,
and instability is the failure of Lyapunov stability. This reading of the page's stability,
with nonnegative paths with $S_v + I_v > 0$ from time $-\tau$ on and closeness over the whole
past, is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/delayed-malaria-model-with-standard-incidence/`
`local-stability-of-the-disease-free-equilibrium.md`, which credits [S. Guo, M. He and J.-A. Cui,
*Global stability of a time-delayed malaria model with standard incidence rate* (model and
Theorem 2.1 (Section 2); Theorem 3.1 (Section 3))][guo2022globalArxiv] (not read; unverified);
[published as *Acta Mathematicae Applicatae Sinica, English Series* 39(2) (2023),
211–221][guo2023global] (not read; unverified). -/
public theorem_wanted diseaseFree_threshold (p : Parameters) :
    (p.R₀ < 1 → IsLocallyAsymptoticallyStable (fun x ↦ ∃ h, p.Solution h x) (diseaseFree p)) ∧
    (1 < p.R₀ → ¬ IsLyapunovStable (fun x ↦ ∃ h, p.Solution h x) (diseaseFree p))

end WantedExt.Biology.Epidemiology.DelayedStandardIncidenceMalariaWanted
