/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RotorProjection

/-! # Tests for rotor projections -/

open Matrix MathlibExt

-- Both signed equalities hold at either pole of the gimbal axis.
example (g h u : Fin 3 → ℝ) (hg : g ⬝ᵥ g = 1) (hh : h ⬝ᵥ h = 1) (hgh : g ⬝ᵥ h = 0)
    (hu : u ⬝ᵥ u = 1) (hax : u = g ∨ u = -g) :
    let p := Real.sqrt (1 - (u ⬝ᵥ g) ^ 2)
    u ⬝ᵥ h = p ∧ u ⬝ᵥ h = -p := by
  obtain ⟨hp, hz⟩ := (rotor_projection_deficit_sq g h u hg hh hgh hu).2.2.2 hax
  simp [hp, hz]

-- A negative extremal spin projection also forces orthogonality to the torque axis.
example (g h u : Fin 3 → ℝ) (hg : g ⬝ᵥ g = 1) (hh : h ⬝ᵥ h = 1) (hgh : g ⬝ᵥ h = 0)
    (hu : u ⬝ᵥ u = 1) (hs : u ⬝ᵥ h = -Real.sqrt (1 - (u ⬝ᵥ g) ^ 2)) :
    u ⬝ᵥ crossProduct g h = 0 := by
  have frame := rotor_projection_deficit_sq g h u hg hh hgh hu
  exact frame.2.1.mp (frame.2.2.1.mpr (.inr hs))

-- Looking along the torque axis of the coordinate frame gives deficit one.
example :
    let g : Fin 3 → ℝ := ![1, 0, 0]
    let h : Fin 3 → ℝ := ![0, 1, 0]
    let u : Fin 3 → ℝ := ![0, 0, 1]
    Real.sqrt (1 - (u ⬝ᵥ g) ^ 2) ^ 2 - (u ⬝ᵥ h) ^ 2 = 1 := by
  intro g h u
  have frame := rotor_projection_deficit_sq g h u (by simp [g]) (by simp [h]) (by simp [g, h])
    (by simp [u])
  rw [frame.1]
  simp [g, h, u, cross_apply]
