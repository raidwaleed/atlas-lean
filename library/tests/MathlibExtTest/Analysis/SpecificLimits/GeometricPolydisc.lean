/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecificLimits.GeometricPolydisc
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum

/-!
# Tests for the geometric series on the unit polydisc

Throughout, $|z_j| < 1$ for every $j$.

1. In dimension $1$ the sum is the one-variable geometric series, and in dimension $0$ the series
   has the single term $1$.
2. A concrete instance over $\mathbb{R}$: for $z = (1/2, 1/3)$ the sum is $2 \cdot 3/2 = 3$.
3. The sum does not depend on the enumeration: along every bijection of $\mathbb{N}$ with the
   multi-indices, the partial sums of the enumerated series converge to $\prod_j (1 - z_j)^{-1}$.
4. Uniform convergence on the closed polydisc of radius $1/2$, a compact subset of the open
   polydisc.
5. The statement on the unit polydisc in dimension $2$.
-/

open Filter Topology MathlibExt.Analysis.SpecificLimits

namespace MathlibExtTest.Analysis.SpecificLimits.GeometricPolydisc

-- 1. In dimension `1` the series is the one-variable geometric series.
example (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun α : Fin 1 → ℕ => z ^ α 0) (1 - z)⁻¹ := by
  simpa using hasSum_prod_pow_of_norm_lt_one (fun _ : Fin 1 => z) fun _ => hz

-- 1. In dimension `0` the series has the single term `1`.
example (z : Fin 0 → ℂ) : HasSum (fun α : Fin 0 → ℕ => ∏ j, z j ^ α j) 1 := by
  simpa only [Fin.prod_univ_zero] using hasSum_prod_pow_of_norm_lt_one z fun j => j.elim0

-- 2. For `z = (1/2, 1/3)` the sum is `3`.
example : HasSum (fun α : Fin 2 → ℕ => (1 / 2 : ℝ) ^ α 0 * (1 / 3 : ℝ) ^ α 1) 3 := by
  have h := hasSum_prod_pow_of_norm_lt_one (𝕜 := ℝ) ![1 / 2, 1 / 3] fun j => by
    fin_cases j <;> norm_num
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  convert h using 1
  norm_num

-- 3. Along every enumeration of the multi-indices the partial sums converge to the product.
example {n : ℕ} (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ < 1) (e : ℕ ≃ (Fin n → ℕ)) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, ∏ j, z j ^ e k j) atTop
      (𝓝 (∏ j, (1 - z j)⁻¹)) :=
  (e.hasSum_iff.mpr (hasSum_prod_pow_of_norm_lt_one z hz)).tendsto_sum_nat

-- 4. Uniform convergence on the closed polydisc of radius `1/2`.
example {n : ℕ} :
    TendstoUniformlyOn
      (fun (s : Finset (Fin n → ℕ)) (z : Fin n → ℂ) => ∑ α ∈ s, ‖∏ j, z j ^ α j‖)
      (fun z => ∑' α : Fin n → ℕ, ‖∏ j, z j ^ α j‖) atTop (Metric.closedBall 0 (1 / 2)) := by
  refine tendstoUniformlyOn_sum_norm_prod_pow (isCompact_closedBall 0 _) fun z hz j => ?_
  have h₁ : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hz
  calc ‖z j‖ ≤ ‖z‖ := norm_le_pi_norm z j
    _ ≤ 1 / 2 := h₁
    _ < 1 := by norm_num

-- 5. The statement on the unit polydisc in dimension `2`.
example (z : Fin 2 → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    HasSum (fun α : Fin 2 → ℕ => z 0 ^ α 0 * z 1 ^ α 1) ((1 - z 0)⁻¹ * (1 - z 1)⁻¹) := by
  have h := (geometric_series_unit_polydisc (n := 2) (by norm_num)).1 z hz
  simp only [Fin.prod_univ_two] at h
  exact h

end MathlibExtTest.Analysis.SpecificLimits.GeometricPolydisc
