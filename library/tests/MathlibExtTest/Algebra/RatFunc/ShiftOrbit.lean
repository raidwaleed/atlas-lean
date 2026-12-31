/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.RatFunc.ShiftOrbit

open MathlibExt Finset

/-- With one coefficient the tail sum is empty. -/
example {K : Type*} [Field K] (β : K) (c : ℕ → K) (hc : c 0 = 0) :
    algebraMap K (RatFunc K) (c 0) / (RatFunc.X - algebraMap K (RatFunc K) β) = 0 := by
  simpa only [zero_add, sum_range_one, Nat.cast_zero, sub_zero, pow_one,
    Icc_eq_empty_of_lt zero_lt_one, sum_empty, neg_zero] using
    shift_orbit_telescoping β 0 1 c le_rfl (by simpa using hc)

/-- For two opposite coefficients the minus sign in the tail is essential in general. -/
example {K : Type*} [Field K] (a : K) (j : ℕ) (hj : 1 ≤ j) :
    let e := algebraMap K (RatFunc K)
    let x := RatFunc.X (K := K)
    e (-a) / x ^ j + e a / (x - 1) ^ j = -(e a / (x + 1 - 1) ^ j) - -(e a / (x - 1) ^ j) := by
  let c : ℕ → K := fun i ↦ if i = 0 then -a else a
  have hc : ∑ i ∈ range (1 + 1), c i = 0 := by simp [sum_range_succ, c]
  simpa [sum_range_succ, c] using shift_orbit_telescoping (0 : K) 1 j c hj hc
