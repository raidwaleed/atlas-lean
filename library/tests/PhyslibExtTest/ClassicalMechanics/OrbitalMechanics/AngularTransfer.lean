/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.OrbitalMechanics.AngularTransfer
import Physlib.ClassicalMechanics.OrbitalMechanics.VisViva
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Circular speed and a finite transfer in a logarithmic potential -/

open AngularTransfer ClassicalMechanics Set

namespace AngularTransferTest

-- For a point-mass field the general frequency gives Physlib's circular speed.
example (sys : VisViva) (cfg : VisViva.ConfigurationSpace) (Φ : ℝ → ℝ)
    (hr : 0 < cfg.r) (hG : 0 < sys.G) (hM : 0 < sys.M)
    (hΦ : deriv Φ cfg.r = sys.G * sys.M / cfg.r ^ 2) :
    sys.speedCircular cfg = cfg.r * ω Φ cfg.r := by
  rw [sys.speedCircular_eq_radius_mul_angularRate cfg hr hG hM, ω, hΦ, div_div, ← pow_succ]

private lemma log_frequency {r : ℝ} (hr : 0 < r) : ω Real.log r = r⁻¹ := by
  rw [ω, Real.deriv_log, div_eq_mul_inv, ← sq, Real.sqrt_sq (inv_nonneg.mpr hr.le)]

private lemma log_momentum : EqOn (momentum Real.log) id (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  rw [momentum, log_frequency hx', id_eq]
  field_simp

-- Unit masses move from radii 2 and 3 to 1 and 4. Both transfer one unit of momentum.
example :
    let loss := energy Real.log 2 - energy Real.log 1 + (energy Real.log 3 - energy Real.log 4)
    1 / 6 < loss ∧ loss < 3 / 4 := by
  have hp : ∀ r ∈ Ioi (0 : ℝ), 0 < r ∧ 0 < deriv Real.log r ∧ 0 < deriv (momentum Real.log) r := by
    intro r hr
    rw [Real.deriv_log, log_momentum.deriv isOpen_Ioi hr, deriv_id]
    exact ⟨hr, inv_pos.mpr hr, zero_lt_one⟩
  have ha : StrictAntiOn (ω Real.log) (Ioi 0) := by
    intro x hx y hy hxy
    rw [log_frequency hx, log_frequency hy]
    exact (inv_lt_inv₀ hy hx).mpr hxy
  have h := energy_loss_bounds Real.log (Ioi 0) isOpen_Ioi (convex_Ioi _)
    (Real.contDiffOn_log.mono fun _ hx => (show (0 : ℝ) < _ from hx).ne') hp ha
    1 1 1 2 3 4 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [log_momentum (by norm_num), log_momentum (by norm_num)]; norm_num)
    (by rw [log_momentum (by norm_num), log_momentum (by norm_num)]; norm_num)
  norm_num [log_frequency] at h ⊢
  exact h

end AngularTransferTest
