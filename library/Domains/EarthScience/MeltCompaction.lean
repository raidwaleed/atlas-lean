/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Compaction length without matrix shear stress

In a rock column in which melt flows through a viscous solid matrix whose stress is purely
isotropic, the melt mobility at a reference porosity and the bulk viscosity of the matrix set a
length scale, the bulk-only compaction length.
-/

public section

namespace Domains.EarthScience.MeltCompaction

/-- **Melt mobility at the reference porosity.** In a rock column in which melt flows through a
viscous solid matrix, take the melt volume fraction $\phi_0$ at the column's lower boundary as the
reference porosity, let $k_0$ be the permeability at that porosity and let $\mu$ be the melt
viscosity. The corresponding mobility is $K_0 = k_0/\mu$. Here $k_0/0 = 0$, so $K_0 = 0$ when
$\mu = 0$.

Source: introduced here, for all real $k_0$ and $\mu$, of [D. W. Rees Jones and R. F. Katz,
*Reaction-infiltration instability in a compacting porous medium* (p. 4, (2.4) and adjacent
text)][reesjones2018reaction], which is defined there for $k_0, \mu > 0$ and $0 < \phi_0 < 1$
(not read; unverified). -/
noncomputable def mobility (k₀ μ : ℝ) : ℝ :=
  k₀ / μ

/-- **Bulk-only compaction length.** Consider a rock column in which melt flows through a viscous
solid matrix, neglecting deviatoric stress in the solid and keeping only isotropic stress with
constant bulk viscosity $\zeta$. With the mobility $K_0 = k_0/\mu$ at the reference porosity
(`mobility`), where $k_0$ is the permeability there and $\mu$ the melt viscosity, the bulk-only
compaction length is

$$
\delta = \sqrt{K_0\zeta} = \sqrt{\frac{k_0\zeta}{\mu}}.
$$

Here $k_0/0 = 0$ and $\sqrt{x} = 0$ for $x < 0$, so $\delta = 0$ when $\mu = 0$ or $K_0\zeta < 0$.

Source: introduced here, for all real $k_0$, $\zeta$ and $\mu$, of [D. W. Rees Jones and
R. F. Katz, *Reaction-infiltration instability in a compacting porous medium* (§2.1, pp. 2–3,
figure 1 and text around (2.2)–(2.3); p. 4, (2.4) and adjacent text; §2.2, p. 5, paragraph
following (2.9))][reesjones2018reaction], which is defined there for $\zeta, k_0, \mu > 0$ and
$0 < \phi_0 < 1$ (not read; unverified). -/
noncomputable def bulkOnlyCompactionLength (k₀ ζ μ : ℝ) : ℝ :=
  √(mobility k₀ μ * ζ)

end Domains.EarthScience.MeltCompaction
