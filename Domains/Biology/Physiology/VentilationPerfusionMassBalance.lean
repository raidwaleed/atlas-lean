/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.BloodOxygenContent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ventilation–perfusion mass-balance equation

In a steady-state homogeneous lung compartment with alveolar ventilation $\dot{V}_A > 0$,
pulmonary capillary perfusion $\dot{Q} > 0$, inspired oxygen partial pressure $P_{I\mathrm{O}_2} >
0$, alveolar oxygen partial pressure $P_{A\mathrm{O}_2} \in (0, P_{I\mathrm{O}_2})$, mixed-venous
and end-capillary blood oxygen contents $C_{\bar{v}\mathrm{O}_2} < C_{c'\mathrm{O}_2}$, and
unit-conversion constant $\kappa > 0$, equating gas-side removal
$\dot{V}_A (P_{I\mathrm{O}_2} - P_{A\mathrm{O}_2}) = \kappa \dot{V}_{\mathrm{O}_2}$ with
blood-side Fick uptake $\dot{V}_{\mathrm{O}_2} = \dot{Q}(C_{c'\mathrm{O}_2} -
C_{\bar{v}\mathrm{O}_2})$ yields the ventilation–perfusion mass-balance equation
$$\dot{V}_A (P_{I\mathrm{O}_2} - P_{A\mathrm{O}_2}) = \kappa \dot{Q} (C_{c'\mathrm{O}_2} -
C_{\bar{v}\mathrm{O}_2}), \qquad \frac{\dot{V}_A}{\dot{Q}} = \frac{\kappa (C_{c'\mathrm{O}_2} -
C_{\bar{v}\mathrm{O}_2})}{P_{I\mathrm{O}_2} - P_{A\mathrm{O}_2}}.$$

## References

* J. B. West, *Respiratory Physiology: The Essentials*, 9th ed., Lippincott Williams & Wilkins
  (2012), Chapter 5.
* J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer
  (2009), Chapter 14.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.VentilationPerfusionMassBalanceWanted

open Set

/-- The ventilation–perfusion mass-balance equation for a steady-state homogeneous lung
compartment: equating net alveolar oxygen removal from ventilated air to net oxygen uptake
into pulmonary capillary blood. With steady alveolar ventilation `VA > 0` (at BTPS, a single
value encoding equal inspired and expired alveolar ventilation) and pulmonary capillary
perfusion `Q > 0`, inspired oxygen partial pressure `PI > 0` (mmHg), alveolar oxygen partial
pressure `PA ∈ (0, PI)` (mmHg), mixed-venous blood oxygen content `Cv ≥ 0`, end-capillary
blood oxygen content `Cc > Cv` evaluated at `PA` via
`WantedExt.Biology.BloodOxygenContentWanted.bloodOxygenContent` under complete
end-capillary equilibration (so `Cc = bloodOxygenContent K Hb S α PA` with oxygen-binding
capacity `K > 0`, hemoglobin concentration `Hb ≥ 0`, saturation `S ∈ [0, 1]` and solubility
`α > 0`, the domains of the cited content equation), unit-conversion constant `κ > 0`
relating STPD gas uptake to BTPS partial-pressure-times-ventilation (commonly
`κ = 863` mmHg for blood content in mL/mL; `bloodOxygenContent` is in mL O₂ per dL of
blood), and steady-state oxygen uptake rate `VO2` with gas-side balance
`hgas : VA * (PI - PA) = κ * VO2` (net alveolar O2 removal from ventilated air, STPD via
`κ`) and blood-side Fick balance `hblood : VO2 = Q * (Cc - Cv)` (net O2 uptake into
capillary blood), the two fluxes are equal in steady state and
`VA * (PI - PA) = κ * Q * (Cc - Cv)`, equivalently
`VA / Q = κ * (Cc - Cv) / (PI - PA)`.

Variable mapping to the physiology literature: `VA` is `V̇_A`, `Q` is `Q̇`, `PI` is
`P_{I O₂}`, `PA` is `P_{A O₂}`, `Cv` is `C_{v̄ O₂}`, `Cc` is `C_{c' O₂}`, `VO2` is `V̇_O₂`
and `κ` is the conversion constant.

Sources: J. B. West, Respiratory Physiology: The Essentials, 9th ed., Lippincott Williams &
Wilkins (2012), Chapter 5 (ventilation–perfusion equation and steady-state gas mass balance);
J. Keener and J. Sneyd, Mathematical Physiology II: Systems Physiology, 2nd ed., Springer
(2009), Chapter 14 (ventilation–perfusion ratio),
https://doi.org/10.1007/978-0-387-79388-7. End-capillary content via the oxygen content of
blood. -/
public theorem ventilation_perfusion_mass_balance
    {VA Q PI PA Cv Cc K Hb S α κ VO2 : ℝ}
    (hVA : 0 < VA) (hQ : 0 < Q)
    (hPI : 0 < PI) (hPA : PA ∈ Ioo (0 : ℝ) PI)
    (hCv : 0 ≤ Cv)
    (hK : 0 < K) (hα : 0 < α)
    (hHb : 0 ≤ Hb) (hS : S ∈ Icc (0 : ℝ) 1)
    (hCc : Cc = WantedExt.Biology.BloodOxygenContentWanted.bloodOxygenContent K Hb S α PA)
    (hCc_gt : Cv < Cc)
    (hκ : 0 < κ)
    (hgas : VA * (PI - PA) = κ * VO2)
    (hblood : VO2 = Q * (Cc - Cv)) :
    VA * (PI - PA) = κ * Q * (Cc - Cv) ∧
    VA / Q = κ * (Cc - Cv) / (PI - PA) := by
  have _ := hVA; have _ := hPI; have _ := hCv; have _ := hK; have _ := hα
  have _ := hHb; have _ := hS; have _ := hCc; have _ := hCc_gt; have _ := hκ
  have hflux : VA * (PI - PA) = κ * Q * (Cc - Cv) := by
    rw [hgas, hblood]
    ring
  refine ⟨hflux, ?_⟩
  have hQ0 : Q ≠ 0 := ne_of_gt hQ
  have hP0 : PI - PA ≠ 0 := ne_of_gt (sub_pos.mpr hPA.2)
  rw [div_eq_div_iff hQ0 hP0]
  linarith

end WantedExt.Biology.VentilationPerfusionMassBalanceWanted
