/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.SpillCapped
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Spill-capped storage checks

An empty reservoir incurs a shortfall and then spills.

## i. Overview

Capacity is four. The first demand leaves a balance of minus two. The next inflow of eight
covers the shortfall and the new demand of one, with one unit left to spill.

## ii. Key results

The no-spill branch gives the first balance and the full-start branch gives the second.

## iii. Table of contents

- A. Shortfall and refill

## iv. References

- `PhyslibExt.EarthScience.SpillCapped`
-/

open EarthScience

/-! ## A. Shortfall and refill -/

/-- Signed balance for the two steps, held at the final value after the record. -/
private def balance : ℕ → ℝ
  | 0 => 0
  | 1 => -2
  | _ => 4

example :
    let Q : Fin 2 → ℝ := ![0, 8]
    let D : Fin 2 → ℝ := ![2, 1]
    min (0 - suffixDeficitSum D Q 0 1) (4 - requiredStorageAt D Q 1) = -2 ∧
      min (0 - suffixDeficitSum D Q 0 2) (4 - requiredStorageAt D Q 2) = 4 := by
  intro Q D
  have h := SpillCapped.arbitrary_start (by decide : 0 < 2) Q D 4 0 balance
    (by intro i; fin_cases i <;> norm_num [Q]) (by intro i; fin_cases i <;> norm_num [D])
    (by norm_num) (by norm_num) rfl (by intro t ht; interval_cases t <;> norm_num [balance, Q, D])
  exact ⟨(h 1 (by decide)).symm, (h 2 (by decide)).symm⟩
