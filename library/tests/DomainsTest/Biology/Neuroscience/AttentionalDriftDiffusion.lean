/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.AttentionalDriftDiffusion
import Mathlib.Tactic.NormNum

/-!
# Tests for the attentional drift diffusion model
-/

namespace Domains.Biology.Neuroscience.AttentionalDriftDiffusion

open Parameters

/-- Parameters with `d = 2`, `σ = 1`, `θ = 1/2` and `Δt = 1`. -/
private noncomputable def halfDiscount : Parameters where
  d := 2
  σ := 1
  θ := 1 / 2
  Δt := 1
  d_pos := by norm_num
  σ_pos := by norm_num
  θ_nonneg := by norm_num
  θ_le_one := by norm_num
  Δt_pos := by norm_num

-- With values `3` (left) and `1` (right), the drifts are `2 (3 - 1/2) = 5` and
-- `-2 (1 - 3/2) = 1`; their difference `4` is `d (1 - θ) (r_L + r_R) = 2 · 1/2 · 4`.
example : halfDiscount.drift 3 1 true = 5 := by norm_num [halfDiscount, drift]

example : halfDiscount.drift 3 1 false = 1 := by norm_num [halfDiscount, drift]

-- The first step adds the drift of the fixated item and the noise.
example (ε : ℕ → ℝ) : halfDiscount.decisionValue 3 1 (fun _ => true) ε 1 = 5 + ε 1 := by
  norm_num [halfDiscount, decisionValue, drift]

end Domains.Biology.Neuroscience.AttentionalDriftDiffusion
