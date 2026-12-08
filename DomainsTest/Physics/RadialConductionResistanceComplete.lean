/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.RadialConductionResistanceComplete

namespace DomainsTest.Physics.RadialConductionResistanceComplete

open WantedExt.Physics

/-- Positive nonzero test: for `a = 1`, `b = exp 1`, `L = 1`, `k = 1`, the radial conduction
resistance evaluates to `1 / (2 * π) > 0`, and vanishes when `b = a = 1`. -/
theorem test_radialConductionResistance_positive :
    radialConductionResistance 1 (Real.exp 1) 1 1 = 1 / (2 * Real.pi) ∧
    0 < radialConductionResistance 1 (Real.exp 1) 1 1 ∧
    radialConductionResistance 1 1 1 1 = 0 := by
  have h1lt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hspec := radialConductionResistance_spec (a := 1) (b := Real.exp 1) (L := 1) (k := 1)
    one_pos h1lt.le one_pos one_pos
  refine ⟨?_, hspec.2.1 h1lt, hspec.2.2⟩
  rw [hspec.1]
  simp [Real.log_exp]

/-- Negative boundary test: dropping ONLY `hk : 0 < k` (taking `k = -1` while keeping
`0 < a`, `a < b`, `0 < L`) flips the sign of the radial conduction resistance to negative,
refuting `0 < radialConductionResistance a b L k`. -/
theorem test_radialConductionResistance_negative_k :
    let a : ℝ := 1
    let b : ℝ := Real.exp 1
    let L : ℝ := 1
    let k : ℝ := -1
    0 < a ∧ a < b ∧ 0 < L ∧ ¬ (0 < radialConductionResistance a b L k) := by
  have h1lt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  refine ⟨one_pos, h1lt, one_pos, ?_⟩
  rw [radialConductionResistance, div_one, Real.log_exp]
  have hden : 2 * Real.pi * (-1 : ℝ) * 1 < 0 := by
    rw [mul_one, mul_neg_one]
    exact neg_lt_zero.mpr (mul_pos two_pos Real.pi_pos)
  exact not_lt.mpr (div_nonpos_of_nonneg_of_nonpos one_pos.le hden.le)

end DomainsTest.Physics.RadialConductionResistanceComplete
