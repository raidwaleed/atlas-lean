/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddZetaDirichletBetaEulerComplete

namespace MathlibExtTest.NumberTheory.OddZetaDirichletBetaEulerComplete

open Filter Topology MetaMathlibExt

/-- Positive test for `tendsto_integral_sinc_pow` at `k = 1`: `∫_0^R (sin x / x) dx → π / 2`. -/
example : Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ 1) Filter.atTop
    (nhds (Real.pi / 2)) := by
  have h := tendsto_integral_sinc_pow 1 (by norm_num)
  convert h using 2
  simp
  ring

/-- Positive test for `tendsto_integral_sinc_pow` at `k = 3`:
`∫_0^R (sin x / x)^3 dx → 3 * π / 8`. -/
example : Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ 3) Filter.atTop
    (nhds (3 * Real.pi / 8)) := by
  have h := tendsto_integral_sinc_pow 3 (by norm_num)
  convert h using 2
  simp [Finset.sum_range_succ]
  ring

/-- Positive test for `tendsto_sum_sin_pow_div_pow` at `k = 1, t = π / 2`:
`∑_{n=1}^∞ sin(n π / 2) / n = π / 4`. -/
example : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      Real.sin ((n + 1 : ℝ) * (Real.pi / 2)) ^ 1 / ((n : ℝ) + 1) ^ 1) Filter.atTop
    (nhds (Real.pi / 4)) := by
  have hL : Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ 1) Filter.atTop
      (nhds (Real.pi / 2)) := by
    convert tendsto_integral_sinc_pow 1 (by norm_num) using 2
    simp
    ring
  have h := tendsto_sum_sin_pow_div_pow 1 (by norm_num) (Real.pi / 2)
    (fun _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (fun h => by omega) (Real.pi / 2) hL
  convert h using 2
  ring

/-- Positive test for `tendsto_sum_sin_pow_div_pow` at `k = 2, t = π / 2`:
`∑_{n=1}^∞ sin^2(n π / 2) / n^2 = π^2 / 8`. -/
example : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      Real.sin ((n + 1 : ℝ) * (Real.pi / 2)) ^ 2 / ((n : ℝ) + 1) ^ 2) Filter.atTop
    (nhds (Real.pi ^ 2 / 8)) := by
  have hL : Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ 2) Filter.atTop
      (nhds (Real.pi / 2)) := by
    convert tendsto_integral_sinc_pow 2 (by norm_num) using 2
    simp [Finset.sum_range_succ]
    ring
  have h := tendsto_sum_sin_pow_div_pow 2 (by norm_num) (Real.pi / 2)
    (fun h => by omega)
    (fun _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (Real.pi / 2) hL
  convert h using 2
  ring

/-- Negative boundary test for `tendsto_sum_sin_pow_div_pow`: at `k = 1` and `t = 0` (violating
`0 < t < 2π` while `1 ≤ k` and `hL` hold), the partial sums are identically `0`, whereas the
formula `t^(k-1) L - t^k / 2` evaluates to `π / 2 ≠ 0`. -/
example :
    (Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ 1) Filter.atTop
      (nhds (Real.pi / 2))) ∧
    ¬ Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        Real.sin ((n + 1 : ℝ) * 0) ^ 1 / ((n : ℝ) + 1) ^ 1) Filter.atTop
      (nhds ((0 : ℝ) ^ (1 - 1) * (Real.pi / 2) - (0 : ℝ) ^ 1 / 2)) := by
  refine ⟨?_, ?_⟩
  · convert tendsto_integral_sinc_pow 1 (by norm_num) using 2
    simp
    ring
  · intro h
    have h0 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        Real.sin ((n + 1 : ℝ) * 0) ^ 1 / ((n : ℝ) + 1) ^ 1) Filter.atTop (nhds 0) := by
      simp
    have heq := tendsto_nhds_unique h0 h
    simp only [Nat.sub_self, pow_zero, one_mul, pow_one, zero_div, sub_zero] at heq
    linarith [Real.pi_pos]

/-- Negative boundary test for `tendsto_integral_sinc_pow`: at `k = 0` (violating `1 ≤ k`),
`∫_0^R (sin x / x)^0 dx = R` diverges to `+∞` and does not converge to the stated formula. -/
example :
    ¬ Filter.Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ 0) Filter.atTop
      (nhds (Real.pi * ((∑ i ∈ Finset.range (0 / 2 + 1),
          (-1 : ℝ) ^ i * ((0 : ℕ).choose i : ℝ) * ((0 : ℝ) - 2 * i) ^ (0 - 1)) /
        (2 ^ 0 * ((0 - 1).factorial : ℝ))))) := by
  intro h
  have heq : (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ 0) = id := by
    ext R
    simp
  rw [heq] at h
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_id _ h

end MathlibExtTest.NumberTheory.OddZetaDirichletBetaEulerComplete
