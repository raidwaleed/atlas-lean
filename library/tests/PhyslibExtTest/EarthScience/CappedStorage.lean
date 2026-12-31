/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.CappedStorage
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Capped storage checks

## i. Overview

Test a negative fixed balance and a deficit spanning the record boundary.

## ii. Key results

The two-copy requirement can exceed the one-copy requirement.

## iii. Table of contents

- A. Endpoint and feasibility examples

## iv. References

- `PhyslibExt.EarthScience.CappedStorage`
-/

open CappedStorage EarthScience
open Cslib.Bioinformatics.Alignment.ScoreSignificance.SingleSequence

/-! ## A. Endpoint and feasibility examples -/

/-- The endpoint test admits a negative fixed point, but a return cannot start there. -/
example : balance 1 ![0] ![0] (-1) 1 = -1 ∧ ¬ returns 1 ![0] ![0] (-1) := by
  have h := (period_map_and_fixed_points 1 ![0] ![0] (by decide) zero_le_one
    (by simp) (by simp)).1.2.2.2 (by simp [suffixDeficitSum, deficitList, List.ofFn_succ])
  have hm : (-1 : ℝ) ∈ Set.Iic (1 - requiredStorageAt ![0] ![0] 1) := by
    rw [requiredStorageAt_succ _ _ (Nat.zero_lt_succ 0), requiredStorageAt_zero]
    norm_num
  rw [← h] at hm
  exact ⟨hm.2, fun hr => (by norm_num : ¬(0 : ℝ) ≤ -1) (hr.2 0 (by decide)).1⟩

/-- One unit covers each deficit in the first record, but not the two adjacent
withdrawals across the join. -/
example : worstRequiredStorage ![1, 0, 1] ![0, 2, 0] = 1 ∧
    ¬ ∃ s, returns 1 ![0, 2, 0] ![1, 0, 1] s := by
  constructor
  · norm_num [worstRequiredStorage, deficitList, List.ofFn_succ, maxSegScore]
  · rintro ⟨s, hs⟩
    have h := returning_starts_iff_two_cycles_real 1 ![0, 2, 0] ![1, 0, 1]
    obtain ⟨hw, ha⟩ := h.1.mp ⟨s, hs⟩
    have hnext := ((h.2.1 hw ha).2.1 1 (by decide)).2.1
    norm_num [balance, requiredStorageAt, deficitList, List.ofFn_succ, lindley,
      ProbabilityTheory.ReflectedWalk.endpoint] at hnext

/-- A full reservoir can meet demand from the inflow before it spills. -/
example : returns 2 ![3] ![1] 2 := by
  constructor
  · norm_num [balance, deficitList, List.ofFn_succ]
  · intro t ht
    interval_cases t <;> norm_num [balance, deficitList, List.ofFn_succ]

/-- At zero capacity an equal inflow and withdrawal leave a single returning start. -/
example : {s | returns 0 ![1] ![1] s} = {0} := by
  have h := (returning_starts_iff_two_cycles 0 ![1] ![1] (by decide) le_rfl
    (by simp) (by simp)).2.2.2
    (by norm_num [worstRequiredStorage, deficitList, List.ofFn_succ, maxSegScore, Fin.append,
      Fin.addCases]) (by simp [suffixDeficitSum, deficitList, List.ofFn_succ])
  simpa [Finset.range_add_one, Finset.sup'_insert, suffixDeficitSum, deficitList, List.ofFn_succ,
    requiredStorageAt, lindley, ProbabilityTheory.ReflectedWalk.endpoint] using h.2
