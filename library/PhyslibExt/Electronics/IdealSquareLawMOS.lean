/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal square-law MOS transistor

## i. Overview

An explicitly ideal forward nMOS model in the long-channel
gradual-channel square-law approximation, without channel-length
modulation or body effect. With overdrive `u = Vgs - Vth`, drain
voltage `Vds ≥ 0` and a fixed device constant `beta > 0`, the drain
current is `0` in cutoff (`u ≤ 0`), `beta * (u * Vds - Vds^2 / 2)`
in the triode region (`0 ≤ Vds ≤ u`), and `beta * u^2 / 2` in
saturation (`Vds ≥ u`). The model is prioritized cutoff-first; the
two active formulas agree at `Vds = u`. All quantities are real
numbers after a consistent choice of units; `beta`, threshold,
geometry, mobility and temperature are fixed.

## ii. Key results

- `current_of_nonpos`, `current_of_triode`, `current_of_saturation`:
  the region formulas of the prioritized model.
- `triode_eq_saturation_at_boundary` and `current_at_boundary`: the
  active formulas agree at `Vds = u`, and for `u > 0` the current
  there is their common value.
- `continuousAt_u_zero` (for `beta > 0` and `Vds ≥ 0`) and
  `continuousAt_vds_boundary`, `continuousAt_u_boundary`,
  `continuousAt_joint_boundary` (for any real `beta`): continuity in `u`
  at the cutoff threshold `u = 0`, and across the active boundary, in
  `Vds` and jointly at `Vds = u` for `u > 0` and in `u` at `u = Vds`
  for `Vds > 0`.
  No differentiability at any boundary is claimed.
- `hasDerivAt_u_triode`, `hasDerivAt_vds_triode`,
  `hasDerivAt_u_saturation`, `hasDerivAt_vds_saturation`: the
  regional transconductance `gm` and output conductance `gds` on the
  open smooth regions only.
- `idealSquareLawMOS_spec`: the bundled contract.

## iii. Table of contents

- A. The square-law current model

## iv. References

- A. S. Sedra and K. C. Smith, *Microelectronic Circuits*, eighth
  edition, Oxford University Press, 2020: the square-law MOSFET
  current model in the triode and saturation regions and the
  regional small-signal conductances `gm` and `gds`.

## A. The square-law current model
-/

@[expose] public section

open Topology Filter Set

namespace PhyslibExt.Electronics.IdealSquareLawMOS

/-- Triode (linear-region) formula: beta*(u*Vds - Vds^2/2). -/
noncomputable def triodeCurrent (beta u Vds : ℝ) : ℝ :=
  beta * (u * Vds - Vds ^ 2 / 2)

/-- Saturation formula: beta*u^2/2. -/
noncomputable def saturationCurrent (beta u : ℝ) : ℝ :=
  beta * u ^ 2 / 2

/-- Prioritized ideal forward nMOS drain current:
cutoff 0 if u <= 0; else triode if Vds <= u; else saturation.
Defined for all real inputs: for u > 0 the triode branch also covers
Vds < 0, where the current is negative when beta > 0. The forward
domain is beta > 0, Vds >= 0. -/
noncomputable def current (beta u Vds : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if Vds ≤ u then triodeCurrent beta u Vds
  else saturationCurrent beta u

/-- For beta > 0, the drain current is nonnegative on the forward
domain Vds >= 0 (for every u). -/
lemma current_nonneg (beta u Vds : ℝ) (hbeta : 0 < beta)
    (hV : 0 ≤ Vds) :
    0 ≤ current beta u Vds := by
  unfold current triodeCurrent saturationCurrent
  split_ifs with _ hVu
  · exact le_rfl
  · refine mul_nonneg hbeta.le ?_
    nlinarith only [mul_nonneg hV (sub_nonneg.mpr hVu)]
  · positivity

/-- Cutoff region: u <= 0 gives current 0, with priority over all
other branches. -/
lemma current_of_nonpos (beta u Vds : ℝ) (hu : u ≤ 0) :
    current beta u Vds = 0 := by
  simp [current, hu]

/-- Triode region: Vds <= u with u > 0 gives
beta*(u*Vds - Vds^2/2). -/
lemma current_of_triode (beta u Vds : ℝ) (hu : 0 < u)
    (hVu : Vds ≤ u) :
    current beta u Vds = triodeCurrent beta u Vds := by
  have h1 : ¬ u ≤ 0 := by linarith
  simp [current, h1, hVu]

/-- Saturation region value: u > 0 and u <= Vds gives beta*u^2/2.
At Vds = u this is the common boundary value; the definition itself
selects the triode branch there. -/
lemma current_of_saturation (beta u Vds : ℝ) (hu : 0 < u)
    (hVu : u ≤ Vds) :
    current beta u Vds = saturationCurrent beta u := by
  have h1 : ¬ u ≤ 0 := by linarith
  unfold current
  simp only [h1, ite_false]
  by_cases h : Vds ≤ u
  · simp only [h, ite_true]
    have hVu_eq : Vds = u := le_antisymm h hVu
    subst hVu_eq
    unfold triodeCurrent saturationCurrent
    ring
  · simp [h]

/-- Both active formulas agree at Vds = u:
beta*(u*u - u^2/2) = beta*u^2/2. -/
lemma triode_eq_saturation_at_boundary (beta u : ℝ) :
    triodeCurrent beta u u = saturationCurrent beta u := by
  unfold triodeCurrent saturationCurrent
  ring

/-- For u > 0, at the active boundary Vds = u the device current is
the common value of the two active formulas. -/
lemma current_at_boundary (beta u : ℝ) (hu : 0 < u) :
    current beta u u = triodeCurrent beta u u
      ∧ current beta u u = saturationCurrent beta u := by
  constructor
  · exact current_of_triode beta u u hu le_rfl
  · exact current_of_saturation beta u u hu le_rfl

/-- Continuity in u at cutoff onset u = 0, for beta > 0 and fixed
Vds >= 0: both sides approach the cutoff value 0. For Vds < 0 the
triode branch tends to -beta*Vds^2/2 instead. -/
lemma continuousAt_u_zero (beta Vds : ℝ) (hbeta : 0 < beta)
    (hV : 0 ≤ Vds) :
    ContinuousAt (fun u : ℝ => current beta u Vds) 0 := by
  have hcont : Continuous (fun u : ℝ => beta * u ^ 2 / 2) := by fun_prop
  have htend : Filter.Tendsto (fun u : ℝ => beta * u ^ 2 / 2) (nhds 0) (nhds 0) := by
    simpa using hcont.tendsto 0
  rw [ContinuousAt, current_of_nonpos beta 0 Vds le_rfl]
  refine squeeze_zero (fun u => current_nonneg beta u Vds hbeta hV) (fun u => ?_) htend
  unfold current triodeCurrent saturationCurrent
  split_ifs
  · positivity
  · nlinarith only [mul_nonneg hbeta.le (sq_nonneg (u - Vds))]
  · exact le_rfl

/-- Let `X` be a pseudometric space and let `beta : ℝ` be fixed.
If `U, V : X → ℝ` are continuous at `x`, with `0 < U x` and
`V x = U x` (a point of the active boundary), then
`y ↦ current beta (U y) (V y)` is continuous at `x`. -/
private lemma continuousAt_current_of_boundary {X : Type*} [PseudoMetricSpace X]
    (beta : ℝ) (U V : X → ℝ) (x : X) (hU : ContinuousAt U x)
    (hV : ContinuousAt V x) (hxU : 0 < U x) (hxeq : V x = U x) :
    ContinuousAt (fun y => current beta (U y) (V y)) x := by
  have htri : ContinuousAt (fun y => triodeCurrent beta (U y) (V y)) x := by
    unfold triodeCurrent
    fun_prop
  have hsat : ContinuousAt (fun y => saturationCurrent beta (U y)) x := by
    unfold saturationCurrent
    fun_prop
  have hagree : triodeCurrent beta (U x) (V x) = saturationCurrent beta (U x) := by
    rw [hxeq]
    exact triode_eq_saturation_at_boundary beta (U x)
  have hgcont : ContinuousAt (fun y => if V y ≤ U y then triodeCurrent beta (U y) (V y)
      else saturationCurrent beta (U y)) x := by
    rw [ContinuousAt, ite_eq_left hxeq.le]
    refine Tendsto.if' htri.tendsto ?_
    rw [hagree]
    exact hsat.tendsto
  have heq : (fun y => current beta (U y) (V y)) =ᶠ[nhds x]
      (fun y => if V y ≤ U y then triodeCurrent beta (U y) (V y) else saturationCurrent beta (U y)) := by
    filter_upwards [hU.eventually (Ioi_mem_nhds hxU)] with y hy
    have h1 : ¬ U y ≤ 0 := not_le.mpr hy
    unfold current
    simp [h1]
  exact hgcont.congr_of_eventuallyEq heq

/-- Continuity in Vds across the active boundary Vds = u, for any
real beta and u > 0 fixed. -/
lemma continuousAt_vds_boundary (beta u : ℝ)
    (hu : 0 < u) :
    ContinuousAt (fun Vds : ℝ => current beta u Vds) u := by
  exact continuousAt_current_of_boundary beta (fun _ => u) id u
    continuousAt_const continuousAt_id hu rfl

/-- Continuity in u across the active boundary u = Vds, for any real
beta and Vds > 0 fixed. -/
lemma continuousAt_u_boundary (beta Vds : ℝ)
    (hV : 0 < Vds) :
    ContinuousAt (fun u : ℝ => current beta u Vds) Vds := by
  exact continuousAt_current_of_boundary beta id (fun _ => Vds) Vds
    continuousAt_id continuousAt_const hV rfl

/-- Joint continuity in (u, Vds) across the active boundary at (u, u),
for any real beta and u > 0. -/
lemma continuousAt_joint_boundary (beta u : ℝ)
    (hu : 0 < u) :
    ContinuousAt (fun p : ℝ × ℝ => current beta p.1 p.2) (u, u) := by
  exact continuousAt_current_of_boundary beta Prod.fst Prod.snd (u, u)
    continuousAt_fst continuousAt_snd hu rfl

/-- Cutoff interior, gm: derivative in u is 0 for u < 0. -/
lemma hasDerivAt_u_cutoff (beta u Vds : ℝ) (hu : u < 0) :
    HasDerivAt (fun u' : ℝ => current beta u' Vds) 0 u := by
  refine (hasDerivAt_const u 0).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hu] with u' hu'
    using current_of_nonpos beta u' Vds (le_of_lt hu')

/-- Cutoff interior, gds: derivative in Vds is 0 for u < 0. -/
lemma hasDerivAt_vds_cutoff (beta u Vds : ℝ) (hu : u < 0) :
    HasDerivAt (fun V : ℝ => current beta u V) 0 Vds := by
  simp only [current_of_nonpos beta u _ hu.le]
  exact hasDerivAt_const Vds 0

/-- Triode interior, gm: derivative in u is beta*Vds
for 0 < Vds < u. -/
lemma hasDerivAt_u_triode (beta u Vds : ℝ) (hV : 0 < Vds)
    (hVu : Vds < u) :
    HasDerivAt (fun u' : ℝ => current beta u' Vds) (beta * Vds) u := by
  have htri : HasDerivAt (fun u' : ℝ => triodeCurrent beta u' Vds) (beta * Vds) u := by
    simpa [triodeCurrent] using
      (((hasDerivAt_id' u).mul_const Vds).sub_const (Vds ^ 2 / 2)).const_mul beta
  refine htri.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hVu] with u' hu'
    using current_of_triode beta u' Vds (hV.trans hu') (le_of_lt hu')

/-- The derivative of `y ↦ y ^ 2 / 2` at `x` is `x`. -/
private lemma hasDerivAt_sq_div_two (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  simpa using hpow.div_const (2 : ℝ)

/-- Triode interior, gds: derivative in Vds is beta*(u - Vds)
for 0 < Vds < u. -/
lemma hasDerivAt_vds_triode (beta u Vds : ℝ) (hV : 0 < Vds)
    (hVu : Vds < u) :
    HasDerivAt (fun V : ℝ => current beta u V) (beta * (u - Vds)) Vds := by
  have htri : HasDerivAt (fun V : ℝ => triodeCurrent beta u V) (beta * (u - Vds)) Vds := by
    simpa [triodeCurrent] using
      (((hasDerivAt_id' Vds).const_mul u).fun_sub (hasDerivAt_sq_div_two Vds)).const_mul beta
  refine htri.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hVu] with V hV'
    using current_of_triode beta u V (hV.trans hVu) (le_of_lt hV')

/-- Saturation interior, gm: derivative in u is beta*u
for 0 < u < Vds. -/
lemma hasDerivAt_u_saturation (beta u Vds : ℝ) (hu : 0 < u)
    (hVu : u < Vds) :
    HasDerivAt (fun u' : ℝ => current beta u' Vds) (beta * u) u := by
  have hsat : HasDerivAt (fun u' : ℝ => saturationCurrent beta u') (beta * u) u := by
    simpa [saturationCurrent, mul_div_assoc] using (hasDerivAt_sq_div_two u).const_mul beta
  refine hsat.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu hVu] with u' hu'
    using current_of_saturation beta u' Vds hu'.1 hu'.2.le

/-- Saturation interior, gds: derivative in Vds is 0
for 0 < u < Vds. -/
lemma hasDerivAt_vds_saturation (beta u Vds : ℝ) (hu : 0 < u)
    (hVu : u < Vds) :
    HasDerivAt (fun V : ℝ => current beta u V) 0 Vds := by
  refine (hasDerivAt_const Vds (saturationCurrent beta u)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hVu] with V hV'
    using current_of_saturation beta u V hu (le_of_lt hV')

/-- Triode gds is nonnegative on the closed triode region:
0 <= beta*(u - Vds) when beta > 0 and Vds <= u. -/
lemma triode_gds_nonneg (beta u Vds : ℝ) (hbeta : 0 < beta)
    (hVu : Vds ≤ u) :
    0 ≤ beta * (u - Vds) := by
  exact mul_nonneg hbeta.le (sub_nonneg.mpr hVu)

/-- Ideal long-channel square-law nMOS, bundled for beta > 0:
prioritized piecewise current, boundary agreement, continuity in u
at u = 0 for Vds >= 0, continuity in Vds and joint continuity across
Vds = u for u > 0, regional gm/gds on open regions,
nonnegative triode gds, and nonnegative current on Vds >= 0. No
derivative at any boundary and no global smoothness is asserted. -/
lemma idealSquareLawMOS_spec (beta : ℝ) (hbeta : 0 < beta) :
    (∀ u Vds : ℝ, 0 ≤ Vds → u ≤ 0 → current beta u Vds = 0)
    ∧ (∀ u Vds : ℝ, 0 ≤ Vds → 0 < u → Vds ≤ u →
        current beta u Vds = triodeCurrent beta u Vds)
    ∧ (∀ u Vds : ℝ, 0 < u → u ≤ Vds →
        current beta u Vds = saturationCurrent beta u)
    ∧ (∀ u : ℝ, triodeCurrent beta u u = saturationCurrent beta u)
    ∧ (∀ Vds : ℝ, 0 ≤ Vds →
        ContinuousAt (fun u : ℝ => current beta u Vds) 0)
    ∧ (∀ u : ℝ, 0 < u →
        ContinuousAt (fun Vds : ℝ => current beta u Vds) u)
    ∧ (∀ u : ℝ, 0 < u →
        ContinuousAt (fun p : ℝ × ℝ => current beta p.1 p.2) (u, u))
    ∧ (∀ u Vds : ℝ, u < 0 →
        HasDerivAt (fun u' : ℝ => current beta u' Vds) 0 u)
    ∧ (∀ u Vds : ℝ, u < 0 →
        HasDerivAt (fun V : ℝ => current beta u V) 0 Vds)
    ∧ (∀ u Vds : ℝ, 0 < Vds → Vds < u →
        HasDerivAt (fun u' : ℝ => current beta u' Vds) (beta * Vds) u)
    ∧ (∀ u Vds : ℝ, 0 < Vds → Vds < u →
        HasDerivAt (fun V : ℝ => current beta u V) (beta * (u - Vds)) Vds)
    ∧ (∀ u Vds : ℝ, 0 < u → u < Vds →
        HasDerivAt (fun u' : ℝ => current beta u' Vds) (beta * u) u)
    ∧ (∀ u Vds : ℝ, 0 < u → u < Vds →
        HasDerivAt (fun V : ℝ => current beta u V) 0 Vds)
    ∧ (∀ u Vds : ℝ, Vds ≤ u → 0 ≤ beta * (u - Vds))
    ∧ (∀ u Vds : ℝ, 0 ≤ Vds → 0 ≤ current beta u Vds) :=
  ⟨fun u Vds _ => current_of_nonpos beta u Vds,
    fun u Vds _ => current_of_triode beta u Vds,
    current_of_saturation beta,
    triode_eq_saturation_at_boundary beta,
    fun Vds => continuousAt_u_zero beta Vds hbeta,
    continuousAt_vds_boundary beta,
    continuousAt_joint_boundary beta,
    hasDerivAt_u_cutoff beta, hasDerivAt_vds_cutoff beta,
    hasDerivAt_u_triode beta, hasDerivAt_vds_triode beta,
    hasDerivAt_u_saturation beta, hasDerivAt_vds_saturation beta,
    fun u Vds => triode_gds_nonneg beta u Vds hbeta,
    fun u Vds => current_nonneg beta u Vds hbeta⟩

end PhyslibExt.Electronics.IdealSquareLawMOS
