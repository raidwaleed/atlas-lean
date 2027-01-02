/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SampleMeanSquaredDeviation
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.LinearCombination

/-!
# Sample variance under deletion

`sampleVariance_deletion_self_bound` bounds the effect of removing each observation and
recomputing the mean. The sum of squares is not normalized by the sample size.
-/

public section

open Finset
open MathlibExt.Probability.FiniteProbability

namespace MathlibExt

/-- **Quadratic self-bound for the sample variance.** For `n ≥ 2` real observations in `[0, 1]`,
let `F` be the sum of squared deviations from their mean, i.e., `n` times the sample variance
with divisor `n`. Let `D i` be the decrease in `F` when observation `i` is removed and the mean
is recomputed on the remaining observations. Each `D i` lies in `[0, 1]`, and the sum of the
squares of these decreases is at most `F`. -/
theorem sampleVariance_deletion_self_bound (n : ℕ) (x : Fin n → ℝ) (hn : 2 ≤ n)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    let μ := (∑ j, x j) / n
    let μ' := fun i => (∑ j ∈ univ.erase i, x j) / ((n : ℝ) - 1)
    let F := ∑ j, (x j - μ) ^ 2
    let D := fun i => F - ∑ j ∈ univ.erase i, (x j - μ' i) ^ 2
    (∀ i, D i ∈ Set.Icc 0 1) ∧ ∑ i, D i ^ 2 ≤ F := by
  intro μ μ' F D
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hn0 := zero_lt_one.trans hn1
  have hm := sub_pos.mpr hn1
  let r := ((n : ℝ) - 1) / n
  have hr : 0 ≤ r := div_nonneg hm.le hn0.le
  have hr1 : r ≤ 1 := (div_le_one hn0).2 (sub_le_self _ zero_le_one)
  have bound (i : Fin n) : D i ∈ Set.Icc 0 1 ∧ D i ^ 2 ≤ (x i - μ) ^ 2 := by
    let s := univ.erase i
    have hc : (s.card : ℝ) = n - 1 := by
      simp only [s, cast_card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hb : μ' i ∈ Set.Icc 0 1 := by
      refine ⟨div_nonneg (sum_nonneg fun j _ => (hx j).1) hm.le, (div_le_one hm).2 ?_⟩
      simpa only [nsmul_eq_mul, mul_one, hc] using sum_le_card_nsmul s x 1 fun j _ => (hx j).2
    have hmean : (n : ℝ) * μ = ((n : ℝ) - 1) * μ' i + x i := by
      dsimp only [μ, μ']
      rw [mul_div_cancel₀ _ hn0.ne', mul_div_cancel₀ _ hm.ne', sum_erase_add _ _ (mem_univ i)]
    have hshift : x i - μ = r * (x i - μ' i) := by
      unfold r
      rw [div_mul_eq_mul_div₀, eq_div_iff hn0.ne']
      linear_combination -hmean
    -- Recenter only the surviving entries, then put the deleted term back into the full sum.
    have hsplit : ∑ j ∈ s, (x j - μ) ^ 2 =
        ∑ j ∈ s, (x j - μ' i) ^ 2 + ((n : ℝ) - 1) * (μ' i - μ) ^ 2 := by
      rw [← sum_coe_sort s (fun j => (x j - μ) ^ 2), ← sum_coe_sort s (fun j => (x j - μ' i) ^ 2)]
      simpa only [sampleMean_eq_sum_div, sum_coe_sort, Fintype.card_coe, hc] using
        sum_sq_sub_eq_sum_sq_sub_sampleMean_add (fun j : s => x j) μ
    have hD : D i = (x i - μ) * (x i - μ' i) := by
      dsimp only [D, F]
      rw [← sum_erase_add univ (fun j => (x j - μ) ^ 2) (mem_univ i), hsplit]
      linear_combination (μ - μ' i) * hmean
    have hDr : D i = r * (x i - μ' i) ^ 2 := by rw [hD, hshift, mul_assoc, sq]
    have hsq : (x i - μ' i) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_sub_le_iff]
      exact ⟨(sub_le_self _ hb.1).trans (hx i).2, (sub_le_self _ (hx i).1).trans hb.2⟩
    have h0 : 0 ≤ D i := hDr ▸ mul_nonneg hr (sq_nonneg _)
    have hle : D i ≤ r := hDr.le.trans (mul_le_of_le_one_right hr hsq)
    refine ⟨⟨h0, hle.trans hr1⟩, ?_⟩
    calc
      D i ^ 2 ≤ r * D i := by rw [sq]; exact mul_le_mul_of_nonneg_right hle h0
      _ = (x i - μ) ^ 2 := by rw [hD, mul_left_comm, ← hshift, sq]
  exact ⟨fun i => (bound i).1, sum_le_sum fun i _ => (bound i).2⟩

end MathlibExt
