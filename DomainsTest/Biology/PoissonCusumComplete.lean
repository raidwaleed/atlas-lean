/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PoissonCusumComplete
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.PoissonCusumComplete

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.PoissonCusumWanted
open scoped NNReal

/-- Positive nonzero test (`μ₀ = 1`, `μ₁ = 2`, `h = 1`, `γ = 1 / 2`): verifies `0 < log 2`,
`1 < k < 2`, the EWMA closed form `ewma (1 / 2) 2 (fun i => i + 1) = 5 / 4`, and first alarm
at `n = 1` for constant count sequence `y = fun _ => 5`. -/
theorem test_poisson_cusum_and_ewma :
    let a := Real.log ((2 : ℝ) / 1)
    let k := ((2 : ℝ) - 1) / (Real.log 2 - Real.log 1)
    0 < a ∧ (1 : ℝ) < k ∧ k < 2 ∧
      ewma (1 / 2 : ℝ) 2 (fun i => i + 1) = 5 / 4 ∧
      hittingAfter (countCusum k) (Set.Ioi (1 : ℝ)) 1 (fun _ => 5) = (1 : WithTop ℕ) := by
  have hmain := poissonCusum_likelihoodRatio 1 2 (by norm_num) (by norm_num) 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, ?_, ?_⟩
  · rw [hmain.2.2.2.2.2.2.2.1]
    simp [Finset.sum_range_succ]
    norm_num
  · have halarm := hmain.2.2.2.2.2.1 (fun _ => 5) 1
    simp only [NNReal.coe_ofNat, NNReal.coe_one, Nat.cast_one] at halarm
    rw [halarm]
    refine ⟨le_rfl, ?_, fun j hj1 hjlt => by omega⟩
    simp only [countCusum, zero_add]
    have hk2 : ((2 : ℝ) - 1) / (Real.log 2 - Real.log 1) < 2 := hmain.2.2.1
    have hlt : (1 : ℝ) < (5 : ℝ) - ((2 : ℝ) - 1) / (Real.log 2 - Real.log 1) := by linarith
    exact lt_max_of_lt_right hlt

/-- Genuine negative boundary test: dropping `μ₀ < μ₁` by swapping `μ₀ = 2`, `μ₁ = 1` preserves
`0 < μ₀`, `0 < h`, and `0 < γ ≤ 1`, yet `a = log (1 / 2) < 0` (violating `0 < a`). -/
theorem test_reversed_means_violates_a_pos :
    (0 : ℝ≥0) < 2 ∧ ¬ (0 < Real.log ((1 : ℝ) / 2)) := by
  refine ⟨by norm_num, ?_⟩
  have hneg : Real.log ((1 : ℝ) / 2) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  linarith

end DomainsTest.Biology.PoissonCusumComplete
