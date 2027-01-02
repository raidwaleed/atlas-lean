/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.ThresholdSum
import Mathlib.Tactic.NormNum

/-! # Endpoint cases for the threshold sum -/

open Finset MathlibExt

-- At the shortest length, the comparison holds for every positive pair.
example {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y ^ (-(1 : ℝ) / 2) < x ^ (-(1 : ℝ) / 2) := by
  simpa using (threshold_continuous_strictAnti 1 le_rfl).2
    (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (hx.trans hxy)) hxy

-- The totalized power at zero prevents extending strict decrease to the closed ray.
example : ¬StrictAntiOn (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 2)) (Set.Ici 0) := by
  intro h
  have hlt := h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
  norm_num [Real.zero_rpow (by norm_num : -(1 : ℝ) / 2 ≠ 0)] at hlt

-- The first term gives equality at four. Every longer sum exceeds it.
example : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
  simpa using (threshold_values_one_four_nine 1 le_rfl).2.2.2.2.2.mpr rfl

example {r : ℕ} (hr : 2 ≤ r) : 1 / 2 < ∑ j ∈ Icc 1 r, (4 : ℝ) ^ (-(j : ℝ) ^ 2 / 2) := by
  obtain ⟨_, _, _, _, hle, heq⟩ := threshold_values_one_four_nine r (by omega)
  exact lt_of_le_of_ne hle fun h ↦ (by omega : r ≠ 1) (heq.mp h.symm)

-- Retain the finite remainder at nine rather than just the infinite upper bound.
example : (∑ j ∈ Icc (1 : ℕ) 2, (9 : ℝ) ^ (-(j : ℝ) ^ 2 / 2)) ≤ 4 / 9 := by
  refine (threshold_values_one_four_nine 2 (by decide)).2.2.1.trans_eq ?_
  norm_num
