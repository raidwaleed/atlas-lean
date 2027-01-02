/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reciprocal cost of the small prime powers

Taking differences of adjacent reciprocals of `Nat.lcmUpto` turns the sum of
the small-prime-power costs into a single endpoint term.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Real ArithmeticFunction Chebyshev

/-- The lcm of `1, …, n` gains a factor of the underlying prime when `n + 1` is a prime
power and stays unchanged otherwise. -/
public theorem lcmUpto_succ_ratio (n : ℕ) :
    (n + 1).lcmUpto = n.lcmUpto * (if IsPrimePow (n + 1) then (n + 1).minFac else 1) := by
  have hstep : psi ((n + 1 : ℕ) : ℝ) = psi (n : ℝ) + vonMangoldt (n + 1) := by
    simp only [psi, Nat.floor_natCast, sum_Ioc_succ_top (Nat.zero_le n)]
  rw [psi_eq_log_lcmUpto, psi_eq_log_lcmUpto, vonMangoldt_apply] at hstep
  let p := if IsPrimePow (n + 1) then (n + 1).minFac else 1
  have hp : 0 < p := by dsimp [p]; split <;> simp [Nat.minFac_pos]
  have hlog : log ((n + 1).lcmUpto : ℝ) = log ((n.lcmUpto * p : ℕ) : ℝ) := by
    rw [Nat.cast_mul, log_mul (by exact_mod_cast (Nat.lcmUpto_pos n).ne')
      (by exact_mod_cast hp.ne')]
    simpa [p, apply_ite, log_one] using hstep
  exact_mod_cast log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.lcmUpto_pos (n + 1))))
    (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.lcmUpto_pos n) hp))) hlog

/-- Summing `(p − 1) / lcm(1, …, q)` over prime powers `q ≤ N` with underlying prime `p`
gives exactly `1 − 1 / lcm(1, …, N)` (also for `N = 0`).

Source: [G. Martin, *Denser Egyptian fractions* (p. 251, proof of Prop. 7)][martin2000denser]. -/
public theorem sum_primePower_cost (N : ℕ) :
    (∑ q ∈ (Ioc 0 N).filter IsPrimePow, ((q.minFac : ℚ) - 1) / q.lcmUpto) =
      1 - (1 : ℚ) / N.lcmUpto := by
  rw [sum_filter]
  induction N with
  | zero => simp [Nat.lcmUpto]
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih]
    simp only [lcmUpto_succ_ratio n]
    by_cases h : IsPrimePow (n + 1)
    · simp only [ite_eq_left h, Nat.cast_mul]
      have hL : (n.lcmUpto : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n)
      have hp : ((n + 1).minFac : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.minFac_pos _).ne'
      field_simp
      ring
    · simp [h]

end MathlibExt.NumberTheory.DenseEgyptian
