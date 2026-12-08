/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.FirstOrderConversionComparisonComplete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DomainsTest.Chemistry.FirstOrderConversionComparisonComplete

open Chemistry.FirstOrderConversionComparisonWanted

/-- Positive nonzero test (`k = 1`, `c_Af = 2`, `V_R = 2`, `Q_f = 2`, so `τ = 1` and `Da = 1`):
PFR conversion `1 - exp (-1)` strictly exceeds CSTR conversion `1 / 2`. -/
theorem test_positive_damkohler_strict :
    let c : ℝ → ℝ := fun v => 2 * Real.exp (-v / 2)
    c 2 = 2 * Real.exp (-1) ∧
      (1 - Engineering.Process.CSTR.steady 2 2 1 2 / 2 : ℝ) = 1 / 2 ∧
      (1 / 2 : ℝ) < 1 - Real.exp (-1) := by
  have hc : ∀ v ∈ Set.Icc (0 : ℝ) 2,
      HasDerivWithinAt (fun w : ℝ => 2 * Real.exp (-w / 2))
        ((2 : ℝ)⁻¹ • (-(1 : ℝ) * (2 * Real.exp (-v / 2)))) (Set.Icc 0 2) v := by
    intro v _
    have hlin : HasDerivWithinAt (fun w : ℝ => -w / 2) (-1 / 2) (Set.Icc 0 2) v := by
      simpa using ((hasDerivWithinAt_id v (Set.Icc 0 2)).neg).div_const (2 : ℝ)
    have h := hlin.exp.const_mul (2 : ℝ)
    convert h using 1
    simp only [smul_eq_mul]
    ring
  have hmain := firstOrder_conversion_comparison 1 2 2 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun v => 2 * Real.exp (-v / 2)) (by norm_num) hc
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hmain.1
    rw [Chemistry.Kinetics.firstOrderSol] at h1
    exact h1.trans (by norm_num)
  · exact hmain.2.2.1.trans (by norm_num)
  · have hlt := hmain.2.2.2.2.2.2 (by norm_num)
    rw [hmain.2.1, hmain.2.2.1] at hlt
    norm_num at hlt
    exact hlt

/-- Genuine negative boundary test: dropping `0 ≤ k` by taking `k = -2` with `c_Af = 1`,
`V_R = 1`, `Q_f = 1` preserves `0 < c_Af`, `0 < V_R`, `0 < Q_f`, `c 0 = 1`, and the PFR balance
for `c v = exp (2 * v)`, yet `xCSTR = 2 > 1 - exp 2 = xPFR` (violating `xCSTR ≤ xPFR`). -/
theorem test_negative_rate_constant_reverses_inequality :
    let c : ℝ → ℝ := fun v => Real.exp (2 * v)
    (c 0 = 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt c ((1 : ℝ)⁻¹ • (-(-2 : ℝ) * c v)) (Set.Icc 0 1) v) ∧
    ¬ ((1 - Engineering.Process.CSTR.steady 1 1 (-2) 1 / 1 : ℝ) ≤ 1 - c 1 / 1) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro v _
    have hlin : HasDerivWithinAt (fun w : ℝ => (2 : ℝ) * w) 2 (Set.Icc 0 1) v := by
      simpa using (hasDerivWithinAt_id v (Set.Icc 0 1)).const_mul (2 : ℝ)
    convert hlin.exp using 1
    simp only [smul_eq_mul]
    ring
  · dsimp only
    simp only [Engineering.Process.CSTR.steady]
    norm_num
    linarith [Real.exp_pos 2]

end DomainsTest.Chemistry.FirstOrderConversionComparisonComplete
