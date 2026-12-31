/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Telescoping partial fractions along one shift orbit -/

namespace MathlibExt

open Finset

/-- Let `K` be a field, `β : K`, and `j ≥ 1`. If the coefficients `c 0, …, c N` sum to zero,
then the sum of `c i / (X - β - i)^j` for `0 ≤ i ≤ N` equals `G(X + 1) - G(X)` in `K(X)`,
where `G` uses the negative coefficient tails `-(c i + ⋯ + c N)` for `1 ≤ i ≤ N` with the
same denominators. No distinctness of the poles is required. The positive order describes the
pole case, but the telescoping identity itself also holds for `j = 0`. -/
public theorem shift_orbit_telescoping {K : Type*} [Field K] (β : K) (N j : ℕ) (c : ℕ → K)
    (_hj : 1 ≤ j) (hc : ∑ l ∈ range (N + 1), c l = 0) :
    let e := algebraMap K (RatFunc K)
    let G := fun z : RatFunc K ↦ -∑ i ∈ Icc 1 N,
      e (∑ l ∈ Icc i N, c l) / (z - e β - (i : RatFunc K)) ^ j
    let x := RatFunc.X (K := K)
    (∑ l ∈ range (N + 1), e (c l) / (x - e β - (l : RatFunc K)) ^ j) = G (x + 1) - G x := by
  intro e G x
  let T (i : ℕ) := ∑ l ∈ Icc i N, c l
  let F (z : RatFunc K) (i : ℕ) := e (T i) / (z - e β - i) ^ j
  -- Shifting both the variable and the index leaves the denominator unchanged.
  have step (i : ℕ) (hi : i ∈ range (N + 1)) :
      e (c i) / (x - e β - i) ^ j = F x i - F (x + 1) (i + 1) := by
    have hT : T i = c i + T (i + 1) := by
      simpa only [Ico_add_one_right_eq_Icc] using sum_eq_sum_Ico_succ_bot (mem_range.mp hi) c
    have hshift : x + 1 - e β - ↑(i + 1) = x - e β - i := by
      rw [Nat.cast_succ, add_sub_right_comm, add_sub_add_right_eq_sub]
    unfold F
    rw [hshift, ← sub_div, ← map_sub, hT, add_sub_cancel_right]
  -- The first and last tails vanish, respectively by the hypothesis and by emptiness.
  have h₀ : F x 0 = 0 := by
    simp only [F, T, ← Nat.range_succ_eq_Icc_zero, hc, map_zero, zero_div]
  have hN : F (x + 1) (N + 1) = 0 := by simp [F, T]
  change _ = -(∑ i ∈ Icc 1 N, F (x + 1) i) - -(∑ i ∈ Icc 1 N, F x i)
  rw [sum_congr rfl step, sum_sub_distrib, neg_sub_neg]
  rw [sum_range_eq_add_Ico (F x) (Nat.succ_pos N), h₀, zero_add, Nat.succ_eq_add_one,
    Ico_add_one_right_eq_Icc]
  rw [sum_range_succ _ N, hN, add_zero, range_eq_Ico, sum_Ico_add', zero_add,
    Ico_add_one_right_eq_Icc]

end MathlibExt
