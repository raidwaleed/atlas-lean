/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.HeliumSignalClosedForm
import Mathlib.Tactic.NormNum

/-!
# Tests of the closed form of the orientation-averaged helium-3 signal

With `D_L = 2`, `D_T = 1` and `S₀ = 1`, the anisotropy is `1` and the mean diffusivity is `4 / 3`.

* The signal at `b = 1` is `e⁻¹ √(π / 4) (1 - erfc 1)`.
* The apparent diffusion coefficient `-(1 / b) log S(b)` tends to `4 / 3` as `b → 0⁺`.
-/

public section

open Filter Topology
open WantedExt.Biology.AnisotropicDiffusionWanted CondensedMatter.Diffusion
open WantedExt.Biology.HeliumSignalClosedFormWanted

namespace DomainsTest.Biology.Physiology.HeliumSignalClosedForm

/-- The signal model with `D_L = 2`, `D_T = 1` and `S₀ = 1`. -/
private noncomputable def m : SignalModel 2 1 1 :=
  anisotropicDiffusionModel 2 1 1 one_lt_two one_pos one_pos

private lemma anisotropy_m : m.anisotropy = 1 := by
  rw [m.anisotropy_eq]
  norm_num

private lemma meanDiffusivity_m : m.meanDiffusivity = 4 / 3 := by
  rw [m.meanDiffusivity_eq]
  norm_num

example : m.voxelSignal 1 = Real.exp (-1) * √(Real.pi / 4) * (1 - erfc 1) := by
  have h := ((helium3_signal_closed_form_and_small_b_limit 2 1 1 one_lt_two one_pos one_pos m
    rfl).1 1 one_pos).2
  rw [anisotropy_m] at h
  simpa using h

example : Tendsto (fun b => -(1 / b) * Real.log (m.voxelSignal b)) (𝓝[>] 0) (𝓝 (4 / 3)) := by
  have h := (helium3_signal_closed_form_and_small_b_limit 2 1 1 one_lt_two one_pos one_pos m
    rfl).2
  rw [meanDiffusivity_m] at h
  simpa only [div_one] using h

end DomainsTest.Biology.Physiology.HeliumSignalClosedForm
