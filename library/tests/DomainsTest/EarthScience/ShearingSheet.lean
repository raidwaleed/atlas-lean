/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.ShearingSheet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Checks for the planar shearing sheet
-/

open EarthScience.ShearingSheet MetaMathlibExt

-- The background shear solves the sheet equations for every shear parameter. The pressure may
-- depend on time in any `C¹` way, and only its values on the time interval matter.
example {Ω q : ℝ} (hΩ : 0 < Ω) :
    IsSolution Ω q (Set.Ioi 0) (fun _ => 0) (fun z => -(q * Ω) * z 0) fun z => (z 2)⁻¹ where
  rotation_pos := hΩ
  isOpen_time := isOpen_Ioi
  ordConnected_time := Set.ordConnected_Ioi
  nonempty_time := Set.nonempty_Ioi
  contDiffOn_u := contDiffOn_const
  contDiffOn_v := by fun_prop
  contDiffOn_p := by
    refine ContDiffOn.inv (by fun_prop) fun z hz => ?_
    exact ne_of_gt hz
  momentum_x z _ := by
    simp [partialDeriv]
    ring
  momentum_y z _ := by simp [partialDeriv]
  incompressible z _ := by simp [partialDeriv]

-- The absolute vorticity of the background shear is `(2 - q) Ω`, which fixes the signs.
example (Ω q : ℝ) (z : Fin 3 → ℝ) :
    absoluteVorticity Ω (fun _ => 0) (fun y => -(q * Ω) * y 0) z = (2 - q) * Ω := by
  simp [absoluteVorticity, partialDeriv]
  ring

-- The equations are for the total velocity. A fluid at rest in the rotating frame feels the tidal
-- term, so it is no solution without a pressure gradient.
example : ¬ IsSolution 1 1 Set.univ (fun _ => 0) (fun _ => 0) fun _ => 0 := by
  intro h
  have := h.momentum_x (fun _ => 1) trivial
  norm_num [partialDeriv] at this

-- A wave with `k₀ = -3`, `ℓ = 1` and `A = 2` in the Keplerian sheet with `Ω = 1` swings at the
-- time `2`, where its squared amplitude is `4`.
example :
    let a : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
      (2 / ((-3 + 3 / 2 * t) ^ 2 + 1)) • !₂[-1, -3 + 3 / 2 * t]
    ‖a 2‖ ^ 2 = 4 ∧ ∀ t ≠ 2, ‖a t‖ ^ 2 < 4 := by
  have h := (shearingWave_swing (Ω := 1) (q := 3 / 2) (by norm_num) (by norm_num) (-3)
    (ℓ := 1) (A := 2) (by norm_num)).2.2
  norm_num at h ⊢
  exact h
