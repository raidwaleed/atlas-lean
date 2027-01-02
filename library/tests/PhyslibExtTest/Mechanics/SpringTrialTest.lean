/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.SpringTrial
import Mathlib.Tactic.NormNum

/-!
# Tests for closed-joint load sharing

Check unequal stiffnesses, zero load, and a trial beyond contact loss.

## i. Overview

The signed trial does not cap member unloading at the preload.

## ii. Key results

With stiffnesses two and three, a load of fifteen gives trial increments six and nine.

## iii. Table of contents

* A. Bounds and load cases

## iv. References

* `PhyslibExt.Mechanics.SpringTrial`

## A. Bounds and load cases
-/

open SpringTrial

/-- The bolt carries a proper fraction for two unequal positive stiffnesses. -/
example : 0 < (2 : ℝ) / (2 + 3) ∧ (2 : ℝ) / (2 + 3) < 1 :=
  stiffnessFraction_bounds (by norm_num) (by norm_num)

/-- Neither spring has a force increment at zero load. -/
example {b m F x : ℝ} (hb : 0 < b) (hm : 0 < m) (hF : 0 < F) (h : b * x + m * x = 0) :
    b * x = 0 ∧ m * x = 0 :=
  (trial_load_sharing hb hm hF le_rfl h).2.2 rfl

/-- The displacement `x = 3` satisfies this balance, with trial unloading above preload six. -/
example (x : ℝ) (h : 2 * x + 3 * x = 15) : 2 * x = 6 ∧ 3 * x = 9 ∧ 6 < 3 * x := by
  obtain ⟨bolt, loss, _⟩ := trial_load_sharing (F := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h
  norm_num at bolt loss
  exact ⟨bolt, loss, by rw [loss]; norm_num⟩
