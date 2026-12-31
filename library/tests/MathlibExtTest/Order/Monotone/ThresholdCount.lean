/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.Monotone.ThresholdCount

open MathlibExt Set

-- A crossing at the first positive index leaves no indices to count.
example (s : ℕ → ℝ) (T : ℝ) (hs : Monotone s) (h0 : s 0 ≤ T) (h1 : T < s 1) :
    {j : ℕ | 1 ≤ j ∧ s j ≤ T} = ∅ := by
  exact ((monotone_threshold_count_iff s T hs h0).2.2.1 0 ⟨h0, h1⟩).1.trans
    (Icc_eq_empty_of_lt Nat.zero_lt_one)

-- A bounded sequence can stay at the threshold for arbitrarily many steps.
example (n : ℕ) :
    let s := fun j : ℕ => if j ≤ n then (0 : ℝ) else 1
    {j : ℕ | 1 ≤ j ∧ s j ≤ 0}.ncard = n := by
  intro s
  have hs : Monotone s := by
    intro i j hij
    by_cases hj : j ≤ n
    · simp [s, hj, hij.trans hj]
    · by_cases hi : i ≤ n <;> simp [s, hj, hi]
  exact ((monotone_threshold_count_iff s 0 hs (by simp [s])).2.2.1 n
    ⟨by simp [s], by simp [s]⟩).2

-- With no strict crossing, the index set is infinite.
example (s : ℕ → ℝ) (T : ℝ) (hs : Monotone s) (h : ∀ n, s n ≤ T) :
    {j : ℕ | 1 ≤ j ∧ s j ≤ T}.Infinite := by
  intro hfin
  obtain ⟨k, hk⟩ := (monotone_threshold_count_iff s T hs (h 0)).1.mp hfin
  exact (h k).not_gt hk
