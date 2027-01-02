/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.ConstantDriveCharge
import Mathlib.Tactic.NormNum

/-!
# **Constant current two at unit membrane time**

The first spike occurs at $T=\log 2$ and costs $2\log 2$ units of charge.
-/

namespace DomainsTest.Biology.Neuroscience.ConstantDriveCharge

open Domains.Biology.Neuroscience.ConstantDriveCharge
open MathlibExt.Biology.Biophysics.IntegrateAndFire.Frequency (lifPeriod)

/-- **First hit under current two.** At $\tau=1$ and $\Delta=1/2$, the first hit is
at $\log 2$ and costs $2\log 2$ units of charge.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1–2.2, 3.1–3.3)][borgers2014synchrony]; computed here. -/
public theorem unitTime_halfDuration : FirstUnitHit (driveVoltage 1 (1 / 2)) (Real.log 2) ∧
    Real.log 2 / (1 / 2) = 2 * Real.log 2 := by
  have hc := (constantDrive_threshold (τ := 1) (Δ := 1 / 2) (by norm_num) (by norm_num)).2.2.2
    (by norm_num)
  have ht : lifPeriod 1 0 1 (1 / (1 / 2)) = Real.log 2 := by
    delta lifPeriod
    norm_num
  have hq : firingCharge (1 / (1 / 2)) = 2 * Real.log 2 := by
    delta firingCharge
    norm_num
  rw [ht, hq] at hc
  exact hc

/-- **Unit equilibrium is not reached.** At $\tau=\Delta=1$ no finite first hit exists.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1–2.2, 3.1–3.3)][borgers2014synchrony]; computed here. -/
public theorem unitTime_equalDuration : ¬ ∃ T, FirstUnitHit (driveVoltage 1 1) T := by
  rw [(constantDrive_threshold (τ := 1) (Δ := 1) (by norm_num) (by norm_num)).2.2.1]
  exact lt_irrefl _

end DomainsTest.Biology.Neuroscience.ConstantDriveCharge
