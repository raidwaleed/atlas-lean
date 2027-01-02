/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.PointLoadInversion
import Mathlib.Tactic.NormNum

/-! # Tests for the scalar point-load inverse and its slab specialization -/

open PointLoadInversion

-- The inverse sends deflection 1 to modulus 9 at rigidity 4 and load 48.
example : deflection 4 48 9 = 1 := by
  have h := deflection_bijOn (D := 4) (P := 48) (by norm_num) (by norm_num)
  have hr : recover 4 48 1 = 9 := by norm_num [recover]
  rw [← hr]
  exact h.2.2.2 (by norm_num [Set.mem_Ioi])

-- Nonzero Poisson correction, with slab thickness 2 and rigidity 8.
example {k ℓ : ℝ} (hk : 0 < k) (hℓ : ℓ = √(√(8 / k))) (hz : 2 = 128 / (8 * k * ℓ ^ 2)) :
    k = 8 := by
  have h := recover_subgrade_modulus (E := 9) (h := 2) (ν := -(1 / 2)) (P := 128)
    (by norm_num) (by norm_num) hk (by norm_num) (by norm_num) (by norm_num)
    (by rw [hℓ, ← div_div]; norm_num) hz
  norm_num at h
  exact h
