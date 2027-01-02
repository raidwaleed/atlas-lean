/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.Inventory.FixedYield
import Mathlib.Tactic.NormNum

open Set ProbabilityTheory Domains.OperationsResearch.Inventory
open Domains.OperationsResearch.Inventory.FixedYield

-- At half yield the optimal delivery of two requires an order of four.
example : IsMinOn (fun r ↦ averageCost 2 1 1 (1 / 2 * r)) (Ioi 0) 4 := by
  have h := (order_scaling_and_minima (y := 1 / 2) (by norm_num) (by norm_num)).2.2 2
    (by norm_num)
  have hs : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [mul_one, div_one, show (2 : ℝ) * 2 = 4 by norm_num, hs,
    show (2 : ℝ) / (1 / 2) = 4 by norm_num] using (h.1 1 1 (by norm_num) (by norm_num)).2.2.2

-- With no setup cost there is no positive minimizing delivery.
example : ¬ ∃ q ∈ Ioi (0 : ℝ), IsMinOn (averageCost 2 0 1) (Ioi 0) q := by
  have h := (order_scaling_and_minima zero_lt_one le_rfl).2.2 2 (by norm_num)
  exact (h.2.1 1 zero_lt_one).2.1

-- At the cutoff an interior order between the atoms is optimal.
example :
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let μ := bernoulliMeasure (2 : ℝ) 0 p
    IsMinOn (expectedCost μ (periodCost 1 1)) (Ici 0) 1 := by
  intro p μ
  have h := (order_scaling_and_minima zero_lt_one le_rfl).2.2 2 (by norm_num)
  apply (h.2.2.2.2 p 1 1 zero_lt_one zero_lt_one 1 zero_le_one).2.1.mpr
  exact Or.inr (Or.inr ⟨by norm_num [p], by norm_num⟩)

-- At the atom zero the distribution can jump strictly across the critical fractile.
example :
    let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    let μ := bernoulliMeasure (2 : ℝ) 0 p
    IsMinOn (expectedCost μ (periodCost 1 1)) (Ici 0) 0 ∧ 1 / 2 < μ.real (Iic 0) := by
  intro p μ
  have h := (order_scaling_and_minima zero_lt_one le_rfl).2.2 2 (by norm_num)
  refine ⟨(h.2.2.2.2 p 1 1 zero_lt_one zero_lt_one 0 le_rfl).2.2.mpr ?_, ?_⟩
  all_goals
    norm_num [μ, bernoulliMeasure_real_apply _ measurableSet_Iio,
      bernoulliMeasure_real_apply _ measurableSet_Iic, unitInterval.coe_symm_eq, p]
