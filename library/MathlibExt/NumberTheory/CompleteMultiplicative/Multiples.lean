/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Nat.Factorization.Basic

/-! # Sums of completely multiplicative functions over positive multiples -/

open Finset

namespace MathlibExt

/-- For `f` complex-valued and multiplicative on all pairs of positive integers, the sum
on positive multiples of `d ≥ 1` up to a real `x > 0` is `f d` times the partial sum up to
`x / d`. There are `⌊x / d⌋₊` such multiples. The partial sum is empty below one. Neither
`f 0` nor a normalization at one is prescribed. Positivity of `x` records the stated range;
natural floors also give empty sums when `x ≤ 0`. -/
public theorem sum_multiples_real_cutoff (f : ℕ → ℂ) (x : ℝ) (d : ℕ)
    (hf : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n) (_hx : 0 < x) (hd : 1 ≤ d) :
    let F := fun y : ℝ ↦ ∑ m ∈ Icc 1 ⌊y⌋₊, f m
    let S := (Icc 1 ⌊x⌋₊).filter (fun n ↦ d ∣ n)
    (∑ n ∈ S, f n) = f d * F (x / d) ∧ S.card = ⌊x / d⌋₊ := by
  intro F S
  have hc : S.card = ⌊x / d⌋₊ := by
    rw [Nat.floor_div_natCast]
    simpa only [← Icc_add_one_left_eq_Ioc, zero_add] using Nat.Ioc_filter_dvd_card_eq_div ⌊x⌋₊ d
  let e : ℕ ↪ ℕ := ⟨(d * ·), fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h⟩
  have he : (Icc 1 ⌊x / d⌋₊).map e = S := by
    apply eq_of_subset_of_card_le _ (by simp [hc])
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    rw [Nat.floor_div_natCast, mem_Icc, Nat.le_div_iff_mul_le hd] at hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hm.1, (Nat.mul_comm d m).trans_le hm.2⟩,
      dvd_mul_right d m⟩
  refine ⟨?_, hc⟩
  unfold F
  rw [← he, sum_map, mul_sum]
  exact sum_congr rfl fun m hm ↦ hf d m hd (mem_Icc.mp hm).1

end MathlibExt
