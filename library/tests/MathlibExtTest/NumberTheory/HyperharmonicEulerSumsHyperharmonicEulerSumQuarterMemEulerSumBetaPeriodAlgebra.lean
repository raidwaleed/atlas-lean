/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumQuarterMemEulerSumBetaPeriodAlgebra

/-!
# Tests for quarter-shift hyperharmonic Euler sums
-/

open MetaMathlibExt

-- A positive translate of the first quarter at the highest convergent order.
example : ∃ v ∈ eulerSumBetaPeriodAlgebra, HasSum (fun n : ℕ =>
    generalizedHyperharmonic (n + 2) 2 2 / (((n + 2 : ℕ) : ℂ) + 9 / 4) ^ 3) v := by
  obtain ⟨hs, hm⟩ := hyperharmonicEulerSum_quarter_mem_eulerSumBetaPeriodAlgebra
    2 3 2 (by decide) (9 / 4) ⟨2, Or.inl (by norm_num)⟩
  refine ⟨_, hm, hs.hasSum.congr_fun fun n => ?_⟩
  rw [zpow_natCast, Nat.cast_ofNat]

-- A negative translate of the third quarter with a first power denominator.
example : ∃ v ∈ eulerSumBetaPeriodAlgebra, HasSum (fun n : ℕ =>
    generalizedHyperharmonic (n + 3) 3 0 / (((n + 3 : ℕ) : ℂ) + -13 / 4)) v := by
  obtain ⟨hs, hm⟩ := hyperharmonicEulerSum_quarter_mem_eulerSumBetaPeriodAlgebra
    3 1 0 (by decide) (-13 / 4) ⟨-4, Or.inr (by norm_num)⟩
  refine ⟨_, hm, hs.hasSum.congr_fun fun n => ?_⟩
  rw [zpow_natCast, pow_one, Nat.cast_zero]
