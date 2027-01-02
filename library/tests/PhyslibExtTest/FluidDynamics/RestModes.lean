/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.RestModes

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for waves in a compressible fluid at rest

A fluid with zero bulk viscosity admits both a longitudinal mode and transverse shear.

## i. Overview

Take unit wave number, with the scaled coefficients `γ = L = 4`, `V = 1`.

## ii. Key results

The frequency `-2i` has scaled amplitudes `(1,-i,-1)` and the shear frequency is `-3i/2`.

## iii. Table of contents

- A. A rest state and its modes

## iv. References

The examples are derived here.
-/

@[expose] public noncomputable section

open Complex RestModes

namespace RestModesTests

/-! ## A. A rest state and its modes -/

/-- A rest state with unit mass density, adiabatic speed two and zero bulk viscosity. -/
def fluid : Fluid where
  ρ₀ := 1
  p₀ := 1
  c₀ := 2
  pressureOfDensity r := 4 * r - 3
  ρ₀_pos := by norm_num
  p₀_pos := by norm_num
  c₀_pos := by norm_num
  pressure_ρ₀ := by norm_num
  hasDerivAt_pressure := by
    convert ((hasDerivAt_id' (1 : ℝ)).const_mul 4).sub_const 3 using 1
    norm_num
  T := 3
  s := 0
  η := 3 / 2
  ζ := 0
  κ := 8
  Cp := 4
  Cv := 1
  cT := 1
  h := 1
  isotherm r := r
  adiabat r := 3 * r
  T_pos := by norm_num
  η_pos := by norm_num
  ζ_nonneg := le_rfl
  κ_pos := by norm_num
  Cv_pos := by norm_num
  Cv_lt_Cp := by norm_num
  cT_pos := by norm_num
  isotherm_eq := rfl
  isotherm_deriv := by simpa using hasDerivAt_id' (1 : ℝ)
  adiabat_eq := by norm_num
  adiabat_deriv := by simpa using (hasDerivAt_id' (1 : ℝ)).const_mul 3
  sound := by norm_num
  heat := by norm_num

/-- Propagation in the first coordinate direction. -/
private def q : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private lemma longitudinal_mode : IsLongitudinalTriple fluid q (-2 * I) 1 (-I) (-1) := by
  apply ((amplitude_classification q _ fluid (by simp [q])).2 _ _ _).mpr
  norm_num [cubic, X, L, V, Fluid.γ, Fluid.b, Fluid.DT, fluid, q]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (4 * I) * I_sq
  · ring
  · ring

example : IsMode fluid q (-2 * I) (recover fluid q (0, 1, -I, -1)) := by
  obtain ⟨z, hz, he⟩ := longitudinal_mode
  rw [← he, (plane_wave_equations q (-2 * I) fluid (by simp [q])).2.1 z]
  exact hz

example : ¬ IsLongitudinalTriple fluid q (-2 * I) 0 0 0 := by
  rw [(amplitude_classification q _ fluid (by simp [q])).2]
  simp

example : (∃ u, IsShear fluid q (-3 * I / 2) u) ∧ Module.finrank ℂ (transversePlane q) = 2 := by
  obtain ⟨h, -, hd⟩ := shear_polarizations q fluid (by simp [q])
  refine ⟨(h _).mpr ?_, hd⟩
  norm_num [shearFrequency, Fluid.ν, fluid, q]
  ring

end RestModesTests
