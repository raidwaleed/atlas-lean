/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Powers of an element fixing an idempotent on both sides -/

public section

open Filter

namespace MathlibExt.Analysis.Normed.Algebra

variable {B : Type*}

/-- In a ring, if `P` is idempotent and `A * P = P * A = P`, then subtracting `P` from any
positive power of `A` gives the same power of `A - P`. -/
theorem pow_succ_sub_eq_sub_pow_of_mul_eq [Ring B] {A P : B}
    (hP : P * P = P) (hAP : A * P = P) (hPA : P * A = P) (n : ℕ) :
    A ^ (n + 1) - P = (A - P) ^ (n + 1) := by
  have hmul : (A - P) * P = 0 := by rw [sub_mul, hAP, hP, sub_self]
  induction n with
  | zero => simp
  | succ n ih =>
    have hzero : (A - P) ^ (n + 1) * P = 0 := by
      rw [pow_succ, mul_assoc, hmul, mul_zero]
    change A ^ (n + 1 + 1) - P = (A - P) ^ (n + 1 + 1)
    rw [pow_succ A (n + 1), pow_succ (A - P) (n + 1), (sub_eq_iff_eq_add.mp ih),
      add_mul, hPA, mul_sub, hzero, sub_zero, add_sub_cancel_right]

variable [NormedRing B]

/-- In a normed ring, if `P` is idempotent and `A * P = P * A = P`, then for every positive
integer `m` the norm of `A ^ m - P` is at most `‖A - P‖ ^ m`. -/
theorem norm_pow_succ_sub_le_of_mul_eq
    {A P : B}
    (hP : P * P = P) (hAP : A * P = P) (hPA : P * A = P) (n : ℕ) :
    ‖A ^ (n + 1) - P‖ ≤ ‖A - P‖ ^ (n + 1) := by
  rw [pow_succ_sub_eq_sub_pow_of_mul_eq hP hAP hPA n]
  exact norm_pow_le' _ (Nat.succ_pos _)

/-- In a normed ring, if `P` is idempotent, `A * P = P * A = P` and `‖A - P‖ < 1`, then
the positive powers of `A` converge in norm to `P`. -/
theorem tendsto_pow_succ_of_norm_gap
    {A P : B}
    (hP : P * P = P) (hAP : A * P = P) (hPA : P * A = P) (hgap : ‖A - P‖ < 1) :
    Tendsto (fun n : ℕ => A ^ (n + 1)) atTop (nhds P) := by
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    exact tendsto_atTop.2 fun n =>
      eventually_atTop.2 ⟨n, fun m hm => hm.trans (Nat.le_succ m)⟩
  have hzero := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hgap).comp hs
  have hadd := hzero.add (tendsto_const_nhds (x := P) (f := atTop))
  rw [zero_add] at hadd
  refine hadd.congr fun n => ?_
  exact (sub_eq_iff_eq_add.mp (pow_succ_sub_eq_sub_pow_of_mul_eq hP hAP hPA n)).symm

end MathlibExt.Analysis.Normed.Algebra
