/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.VentilationPerfusionMassBalance
import Mathlib.Tactic.NormNum

/-!
# Tests for `ventilation_perfusion_mass_balance`

Positive nonzero test instantiates `ventilation_perfusion_mass_balance` on realistic resting
physiological parameters ($P_{I\mathrm{O}_2} = 150$, $P_{A\mathrm{O}_2} = 100$, $K = 1.34$,
$\mathrm{Hb} = 15$, $S = 1$, $\alpha = 0.003$, $C_{\bar{v}\mathrm{O}_2} = 15$, $\kappa = 8.63$,
$\dot{Q} = 5$) and verifies the nonzero steady-state $\dot{V}_A / \dot{Q}$ ratio. The negative
boundary test drops only the steady-state gas balance `hgas`, keeping all physiological domain
and Fick uptake hypotheses intact, and shows both mass-balance equations fail.
-/

set_option autoImplicit false

namespace WantedExt.Biology.VentilationPerfusionMassBalanceWanted.Test

open Set WantedExt.Biology.BloodOxygenContentWanted

/-- Positive nonzero test on resting physiological parameters: verifies both mass-balance
equations and a strictly positive $\dot{V}_A / \dot{Q}$ ratio. -/
example :
    let K : ℝ := 134 / 100
    let Hb : ℝ := 15
    let S : ℝ := 1
    let α : ℝ := 3 / 1000
    let PI : ℝ := 150
    let PA : ℝ := 100
    let Cv : ℝ := 15
    let Cc : ℝ := bloodOxygenContent K Hb S α PA
    let Q : ℝ := 5
    let κ : ℝ := 863 / 100
    let VO2 : ℝ := Q * (Cc - Cv)
    let VA : ℝ := κ * VO2 / (PI - PA)
    VA * (PI - PA) = κ * Q * (Cc - Cv) ∧
    VA / Q = κ * (Cc - Cv) / (PI - PA) ∧
    0 < VA / Q := by
  dsimp only
  have hCc_val : bloodOxygenContent (134 / 100) 15 1 (3 / 1000) 100 = 204 / 10 := by
    simp [bloodOxygenContent]
    norm_num
  have hres := ventilation_perfusion_mass_balance
    (VA := (863 / 100) * (5 * (bloodOxygenContent (134 / 100) 15 1 (3 / 1000) 100 - 15)) /
      (150 - 100))
    (Q := 5) (PI := 150) (PA := 100) (Cv := 15)
    (Cc := bloodOxygenContent (134 / 100) 15 1 (3 / 1000) 100)
    (K := 134 / 100) (Hb := 15) (S := 1) (α := 3 / 1000) (κ := 863 / 100)
    (VO2 := 5 * (bloodOxygenContent (134 / 100) 15 1 (3 / 1000) 100 - 15))
    (by rw [hCc_val]; norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ rfl (by rw [hCc_val]; norm_num)
    (by norm_num) (by rw [hCc_val]; norm_num) rfl
  refine ⟨hres.1, hres.2, ?_⟩
  rw [hCc_val]
  norm_num

/-- Negative boundary test dropping only `hgas`: all physiological domain constraints and the
Fick blood-side equation hold, yet with non-steady-state ventilation $\dot{V}_A = 1$, both
mass-balance identities fail. -/
example :
    let K : ℝ := 134 / 100
    let Hb : ℝ := 15
    let S : ℝ := 1
    let α : ℝ := 3 / 1000
    let PI : ℝ := 150
    let PA : ℝ := 100
    let Cv : ℝ := 15
    let Cc : ℝ := bloodOxygenContent K Hb S α PA
    let Q : ℝ := 5
    let κ : ℝ := 863 / 100
    let VO2 : ℝ := Q * (Cc - Cv)
    let VA : ℝ := 1
    0 < VA ∧ 0 < Q ∧ 0 < PI ∧ PA ∈ Ioo (0 : ℝ) PI ∧ 0 ≤ Cv ∧ 0 < K ∧ 0 < α ∧
    0 ≤ Hb ∧ S ∈ Icc (0 : ℝ) 1 ∧ Cv < Cc ∧ 0 < κ ∧ VO2 = Q * (Cc - Cv) ∧
    VA * (PI - PA) ≠ κ * Q * (Cc - Cv) ∧
    VA / Q ≠ κ * (Cc - Cv) / (PI - PA) := by
  dsimp only
  have hCc_val : bloodOxygenContent (134 / 100) 15 1 (3 / 1000) 100 = 204 / 10 := by
    simp [bloodOxygenContent]
    norm_num
  rw [hCc_val]
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    by norm_num, rfl, by norm_num, by norm_num⟩

end WantedExt.Biology.VentilationPerfusionMassBalanceWanted.Test
