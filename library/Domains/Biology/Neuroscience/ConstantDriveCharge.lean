/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.IntegrateAndFire.Frequency
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# **Charge at the first spike under constant current**

For a constant current $1/\Delta$, a leaky cell with time constant $\tau$ reaches unit
voltage precisely when $\Delta<\tau$. The delivered charge is $s\log(s/(s-1))$ for
$s=\tau/\Delta>1$.

Source: [C. Börgers, J. Li and N. Kopell, *Approximate, not perfect synchrony maximizes the
downstream effectiveness of excitatory neuronal ensembles* (§§2.2, 3.3)][borgers2014synchrony].
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.ConstantDriveCharge

open Real Set
open MathlibExt.Biology.Biophysics.IntegrateAndFire.FirstHit
open MathlibExt.Biology.Biophysics.IntegrateAndFire.Frequency (lifPeriod)

/-- **Charge function.** At drive ratio $s>1$ the injected charge up to the first spike is
$\varphi(s)=s\log(s/(s-1))$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.3)][borgers2014synchrony]. -/
noncomputable def firingCharge (s : ℝ) : ℝ := s * log (s / (s - 1))

private theorem firingCharge_deriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt firingCharge (log (s / (s - 1)) - 1 / (s - 1)) s := by
  have hspos : 0 < s := zero_lt_one.trans hs
  have hden : 0 < s - 1 := sub_pos.mpr hs
  have hratio := (hasDerivAt_id s).div ((hasDerivAt_id s).sub_const 1) hden.ne'
  apply ((hasDerivAt_id s).mul (hratio.log (div_pos hspos hden).ne')).congr_deriv
  change 1 * log (s / (s - 1)) + s * (_ / (s / (s - 1))) = _
  dsimp
  field_simp
  ring

/-- **More intense constant drive needs less charge.** The function
$\varphi(s)=s\log(s/(s-1))$ is strictly decreasing on $(1,\infty)$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.3)][borgers2014synchrony]. -/
theorem firingCharge_strictAntiOn : StrictAntiOn firingCharge (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun s hs => (firingCharge_deriv hs).continuousAt.continuousWithinAt
  · intro s hs
    have hs1 : 1 < s := interior_subset hs
    have hden : 0 < s - 1 := sub_pos.mpr hs1
    have hr : 1 < s / (s - 1) := (one_lt_div hden).mpr (by linarith)
    have hlog := log_lt_sub_one_of_pos (zero_lt_one.trans hr) hr.ne'
    rw [(firingCharge_deriv hs1).deriv]
    have hid : s / (s - 1) - 1 = 1 / (s - 1) := by field_simp; ring
    linarith

/-- **First unit hit.** A positive time $T$ is a first hit when $v(T)=1$ and $v(t)<1$
for every $0\leq t<T$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§2.1)][borgers2014synchrony]. -/
def FirstUnitHit (v : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ v T = 1 ∧ ∀ t ∈ Ico 0 T, v t < 1

/-- **Voltage under constant current.** For $\tau,\Delta>0$ the voltage from rest under
current $1/\Delta$ is $v(t)=(\tau/\Delta)(1-e^{-t/\tau})$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.2, 3.3)][borgers2014synchrony]. -/
noncomputable def driveVoltage (τ Δ t : ℝ) : ℝ := τ / Δ - τ / Δ * exp (-t / τ)

/-- **Constant-current threshold and efficiency.** For $\tau,\Delta>0$ the voltage solves
$v'=-v/\tau+1/\Delta$ from rest and reaches one precisely for $\Delta<\tau$. In that case
its first hit is at $T=\tau\log((\tau/\Delta)/(\tau/\Delta-1))$ and its charge is
$T/\Delta=\varphi(\tau/\Delta)$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.2, 3.3)][borgers2014synchrony]. -/
theorem constantDrive_threshold {τ Δ : ℝ} (hτ : 0 < τ) (hΔ : 0 < Δ) :
    driveVoltage τ Δ 0 = 0 ∧
    (∀ t, HasDerivAt (driveVoltage τ Δ) (-(driveVoltage τ Δ t) / τ + 1 / Δ) t) ∧
    ((∃ T, FirstUnitHit (driveVoltage τ Δ) T) ↔ Δ < τ) ∧
    (Δ < τ → FirstUnitHit (driveVoltage τ Δ) (lifPeriod τ 0 1 (τ / Δ)) ∧
      lifPeriod τ 0 1 (τ / Δ) / Δ = firingCharge (τ / Δ)) := by
  have hit (h : Δ < τ) : FirstUnitHit (driveVoltage τ Δ) (lifPeriod τ 0 1 (τ / Δ)) := by
    delta FirstUnitHit lifPeriod driveVoltage
    simp only [sub_zero]
    obtain ⟨hpos, heq, hbefore⟩ := lif_first_hit zero_lt_one hτ ((one_lt_div hΔ).mpr h)
    simp only [sub_zero] at hpos heq hbefore
    exact ⟨hpos, heq, fun t ht => hbefore t ht.1 ht.2⟩
  refine ⟨by delta driveVoltage; simp, ?_, ⟨?_, fun h => ⟨_, hit h⟩⟩, ?_⟩
  · intro t
    apply (((((hasDerivAt_id t).neg.div_const τ).exp).const_mul (τ / Δ)).const_sub _).congr_deriv
    delta driveVoltage
    dsimp
    field_simp
    ring
  · rintro ⟨T, hpos, heq, _⟩
    by_contra! hle
    have hlt := lif_no_hit (div_pos hτ hΔ) hτ ((div_le_one hΔ).mpr hle) T hpos.le
    simp only [sub_zero] at hlt
    exact hlt.ne heq
  · intro h
    exact ⟨hit h, by delta lifPeriod firingCharge; simp only [sub_zero]; ring⟩

/-- **Increasing charge with pulse duration.** For fixed $\tau>0$, the charge
$\varphi(\tau/\Delta)$ strictly increases for $0<\Delta<\tau$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.3)][borgers2014synchrony]. -/
theorem driveCharge_strictMonoOn {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (fun Δ => firingCharge (τ / Δ)) (Ioo 0 τ) := by
  intro a ha b hb hab
  apply firingCharge_strictAntiOn ((one_lt_div hb.1).mpr hb.2) ((one_lt_div ha.1).mpr ha.2)
  exact div_lt_div_of_pos_left hτ ha.1 hab

end Domains.Biology.Neuroscience.ConstantDriveCharge
