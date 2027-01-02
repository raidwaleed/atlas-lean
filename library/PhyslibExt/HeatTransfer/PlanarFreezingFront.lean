/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Order.Basic

/-!
# Solute rejection at a planar freezing front

## i. Overview

A binary melt in $z > 0$ freezes from a cooled wall at $z = 0$; a front $z = h(t)$ separates
solid below from liquid above, and the primary solid contains no solute. Solute conservation
across the moving front and local equilibrium there give two interface conditions: the solute
rejection condition, and a temperature condition through the linear liquidus
$T_L(C) = -\Gamma C$.

## ii. Key results

* `linearLiquidus`: the freezing temperature $T_L(C) = -\Gamma C$.
* `SoluteRejectionCondition`: $-D\,G_C(t) = h'(t) C(h^+, t)$.
* `FrontTemperatureCondition`: $T(h(t), t) = T_L(C(h^+, t))$.

## iii. Table of contents

* A. The linear liquidus
* B. The interface conditions

## iv. References

* [M. G. Worster, *Solidification of an alloy from a cooled boundary* (§2, pp. 483–485,
  figure 1(b) and (2.1) for the primary branch; §3, p. 485 for the initial temperature in the
  equilibrium setting, pp. 485–486, (3.1)–(3.2) for transport and boundary data, and p. 486,
  (3.4)–(3.5) for the interface conditions. See also §5, p. 490, (5.7) and the flat-front case
  below it)][worster1986solidification] (not read; unverified)
-/

@[expose] public section

namespace PhyslibExt.HeatTransfer.PlanarFreezingFront

open Filter
open scoped Topology

/-! ## A. The linear liquidus -/

/-- **Linear liquidus.** Consider a binary melt with solute concentration $C$ in the liquid and
eutectic concentration $C_E$, whose primary solid contains no solute. On the branch for this
solid, the freezing temperature is the linear liquidus

$$
T_L(C) = -\Gamma C, \qquad 0 \le C \le C_E, \qquad \Gamma > 0.
$$

The page's conditions $\Gamma > 0$ and $0 \le C \le C_E$ are the arguments `_hΓ` and `_hC`; the
formula does not use them.

Source: as defined on the repository page `graph/roadmap/Analysis/partial-differential-equations/`
`one-phase-stefan-problem/solute-rejection-at-a-planar-freezing-front.md`, which credits
[M. G. Worster, *Solidification of an alloy from a cooled boundary* (§2, pp. 483–485, figure 1(b)
and (2.1) for the primary branch; §3, p. 485 for the initial temperature in the equilibrium
setting, pp. 485–486, (3.1)–(3.2) for transport and boundary data, and p. 486, (3.4)–(3.5) for the
interface conditions. See also §5, p. 490, (5.7) and the flat-front case below
it)][worster1986solidification] (not read; unverified). -/
def linearLiquidus (Γ C_E C : ℝ) (_hΓ : 0 < Γ) (_hC : C ∈ Set.Icc 0 C_E) : ℝ :=
  -Γ * C

/-! ## B. The interface conditions -/

/-- **Solute rejection condition.** In a binary melt in $z > 0$ with liquid solute concentration
$C(z, t)$ and constant liquid diffusivity of solute $D > 0$, let $z = h(t)$, with $h(0) = 0$,
separate solid below from liquid above, and write $h^+$ for the liquid side, with liquid trace
$C(h^+, t) = \lim_{z \downarrow h(t)} C(z, t)$ and liquid-side gradient trace
$G_C(t) = \lim_{z \downarrow h(t)} \partial_z C(z, t)$. Impose solute conservation across the
moving front and local equilibrium there. In this model the solute rejection condition is

$$
-D\,G_C(t) = h'(t) C(h^+, t).
$$

Here $C(h^+, t)$ and $G_C(t)$ are `limUnder (𝓝[>] (h t))` of `fun z => C z t` and of
`fun z => deriv (fun z' => C z' t) z`, and $h'(t)$ is `deriv h t`. The page's assumptions on $D$,
$h$, $C$ and $t$ are the arguments: $D > 0$ (`_hD`), $h(0) = 0$ (`_h0`), $t > 0$, $h(t) > 0$ and
$h'(t) > 0$ (`_ht`, `_hh`, `_hh'`), a liquid trace $C(h^+, t)$ in $[0, C_E]$ (`_hC`),
differentiability of $C(\cdot, t)$ in the liquid near the front (`_hCd`) and a finite gradient
trace (`_hG`); the formula does not use them. The model's initial, wall and far-field data are not
parameters of the condition.

Source: as defined on the repository page `graph/roadmap/Analysis/partial-differential-equations/`
`one-phase-stefan-problem/solute-rejection-at-a-planar-freezing-front.md`, which credits
[M. G. Worster, *Solidification of an alloy from a cooled boundary* (§2, pp. 483–485, figure 1(b)
and (2.1) for the primary branch; §3, p. 485 for the initial temperature in the equilibrium
setting, pp. 485–486, (3.1)–(3.2) for transport and boundary data, and p. 486, (3.4)–(3.5) for the
interface conditions. See also §5, p. 490, (5.7) and the flat-front case below
it)][worster1986solidification] (not read; unverified). -/
def SoluteRejectionCondition (D C_E : ℝ) (h : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (t : ℝ) (_hD : 0 < D)
    (_h0 : h 0 = 0) (_ht : 0 < t) (_hh : 0 < h t) (_hh' : 0 < deriv h t)
    (_hC : ∃ c ∈ Set.Icc 0 C_E, Tendsto (fun z => C z t) (𝓝[>] (h t)) (𝓝 c))
    (_hCd : ∀ᶠ z in 𝓝[>] (h t), DifferentiableAt ℝ (fun z' => C z' t) z)
    (_hG : ∃ g, Tendsto (fun z => deriv (fun z' => C z' t) z) (𝓝[>] (h t)) (𝓝 g)) : Prop :=
  -D * limUnder (𝓝[>] (h t)) (fun z => deriv (fun z' => C z' t) z) =
    deriv h t * limUnder (𝓝[>] (h t)) (fun z => C z t)

/-- **Temperature condition at the front.** In a binary melt in $z > 0$ with temperature
$T(z, t)$ and liquid solute concentration $C(z, t)$, let $z = h(t)$, with $h(0) = 0$, separate
solid below from liquid above, with liquid trace $C(h^+, t) = \lim_{z \downarrow h(t)} C(z, t)$.
Impose solute conservation across the moving front and local equilibrium there. In this model
the temperature condition accompanying the solute rejection condition is

$$
T(h(t), t) = T_L\bigl(C(h^+, t)\bigr),
$$

where $T_L$ is the linear liquidus `linearLiquidus`.

Here $C(h^+, t)$ is `limUnder (𝓝[>] (h t)) (fun z => C z t)`. The page's assumptions on $\Gamma$,
$h$, $C$, $T$ and $t$ are the arguments: $\Gamma > 0$ (`hΓ`), $h(0) = 0$ (`_h0`), $t > 0$,
$h(t) > 0$ and $h'(t) > 0$ (`_ht`, `_hh`, `_hh'`), continuity of $T(\cdot, t)$ across the front
(`_hT`), a liquid trace $C(h^+, t)$ in $[0, C_E]$ (`hC`), differentiability of $C(\cdot, t)$ in
the liquid near the front (`_hCd`) and a finite gradient trace (`_hG`). The formula uses only `hΓ`
and `hC`, which `linearLiquidus` takes; it does not use the others. The model's initial, wall and
far-field data are not parameters of the condition.

Source: as defined on the repository page `graph/roadmap/Analysis/partial-differential-equations/`
`one-phase-stefan-problem/solute-rejection-at-a-planar-freezing-front.md`, which credits
[M. G. Worster, *Solidification of an alloy from a cooled boundary* (§2, pp. 483–485, figure 1(b)
and (2.1) for the primary branch; §3, p. 485 for the initial temperature in the equilibrium
setting, pp. 485–486, (3.1)–(3.2) for transport and boundary data, and p. 486, (3.4)–(3.5) for the
interface conditions. See also §5, p. 490, (5.7) and the flat-front case below
it)][worster1986solidification] (not read; unverified). -/
def FrontTemperatureCondition (Γ C_E : ℝ) (h : ℝ → ℝ) (C T : ℝ → ℝ → ℝ) (t : ℝ) (hΓ : 0 < Γ)
    (_h0 : h 0 = 0) (_ht : 0 < t) (_hh : 0 < h t) (_hh' : 0 < deriv h t)
    (_hT : ContinuousAt (fun z => T z t) (h t))
    (hC : ∃ c ∈ Set.Icc 0 C_E, Tendsto (fun z => C z t) (𝓝[>] (h t)) (𝓝 c))
    (_hCd : ∀ᶠ z in 𝓝[>] (h t), DifferentiableAt ℝ (fun z' => C z' t) z)
    (_hG : ∃ g, Tendsto (fun z => deriv (fun z' => C z' t) z) (𝓝[>] (h t)) (𝓝 g)) : Prop :=
  T (h t) t = linearLiquidus Γ C_E (limUnder (𝓝[>] (h t)) (fun z => C z t)) hΓ
    (by obtain ⟨c, hc, hct⟩ := hC; rwa [hct.limUnder_eq])

end PhyslibExt.HeatTransfer.PlanarFreezingFront
