/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.DelayedMalaria.Equilibrium

/-!
# The disease-free equilibrium of the delayed malaria model with standard incidence

The delayed host–vector malaria model of `Domains.Biology.Epidemiology.DelayedMalaria`, with
counts $S_h, I_h, S_v, I_v$ of susceptible and infected hosts and vectors, recruitment rates
$b, a$, death rates $m, n$, infection rates $c$ (of hosts) and $k$ (of vectors) and an
incubation delay $\tau$:

$$\begin{aligned}
\dot S_h(t) &= b - c\,\frac{I_v(t)}{S_v(t) + I_v(t)}\,S_h(t) - m S_h(t), &
\dot I_h(t) &= c\,\frac{I_v(t-\tau)}{S_v(t-\tau) + I_v(t-\tau)}\,S_h(t-\tau) - m I_h(t),\\
\dot S_v(t) &= a - k I_h(t) S_v(t) - n S_v(t), &
\dot I_v(t) &= k I_h(t) S_v(t) - n I_v(t).
\end{aligned}$$

Its disease-free equilibrium (`diseaseFree`) is the state
$E^0 = (b/m, 0, a/n, 0) = (H, 0, K, 0)$, with `DelayedMalaria.Parameters.H` and
`DelayedMalaria.Parameters.K`; its stability is stated in
`WantedExt.Biology.Epidemiology.DelayedStandardIncidenceMalariaWanted`.

## References

* [S. Guo, M. He and J.-A. Cui, *Global stability of a time-delayed malaria model with standard
  incidence rate* (model and Theorem 2.1 (Section 2); Theorem 3.1 (Section 3))][guo2022globalArxiv]
  (not read; unverified); [published as *Acta Mathematicae Applicatae Sinica, English Series*
  39(2) (2023), 211–221][guo2023global] (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.DelayedStandardIncidenceMalaria

open Domains.Biology.Epidemiology.DelayedMalaria

-- The disease-free equilibrium `E⁰ = (b / m, 0, a / n, 0) = (H, 0, K, 0)`: every host is
-- susceptible and every vector is susceptible, at their recruitment–death balances.
@[nolint docBlame]
noncomputable def diseaseFree (p : Parameters) : State :=
  ![p.H, 0, p.K, 0]

end Domains.Biology.Epidemiology.DelayedStandardIncidenceMalaria
