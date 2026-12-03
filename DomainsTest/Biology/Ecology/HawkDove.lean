/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HawkDove
import Mathlib.Tactic.NormNum

/-! # Checks for the Hawk–Dove unique ESS characterization -/

open Domains.Biology.Ecology.HawkDove
open MathlibExt.Biology.Dynamics.Replicator (IsESS)

-- Costly fights (`V = 2 < 4 = C`): unique ESS is `p = 1 / 2`; neither pure Hawk nor Dove is ESS.
example : IsESS (payoffMatrix 2 4) ![1 / 2, 1 - 1 / 2] :=
  (isESS_iff_of_lt 2 4 (by norm_num) (by norm_num) (1 / 2)).mpr (by norm_num)

example : ¬ IsESS (payoffMatrix 2 4) ![1, 1 - 1] := by
  rw [isESS_iff_of_lt 2 4 (by norm_num) (by norm_num) 1]
  norm_num

example : ¬ IsESS (payoffMatrix 2 4) ![0, 1 - 0] := by
  rw [isESS_iff_of_lt 2 4 (by norm_num) (by norm_num) 0]
  norm_num

-- Cheap fights (`V = 4 > 2 = C`): unique ESS is pure Hawk (`p = 1`).
example : IsESS (payoffMatrix 4 2) ![1, 1 - 1] :=
  (isESS_iff_of_le 4 2 (by norm_num) (by norm_num) 1).mpr rfl

example : ¬ IsESS (payoffMatrix 4 2) ![1 / 2, 1 - 1 / 2] := by
  rw [isESS_iff_of_le 4 2 (by norm_num) (by norm_num) (1 / 2)]
  norm_num

-- Boundary case (`V = C = 2`): pure Hawk is still the unique ESS.
example : IsESS (payoffMatrix 2 2) ![1, 1 - 1] :=
  (isESS_iff_of_le 2 2 (by norm_num) le_rfl 1).mpr rfl
