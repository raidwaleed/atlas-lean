/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PadePoly
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenTaylorGap
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Polynomial Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.DiagonalPade

public lemma scale_le {l : ℕ} (hl : l.Prime) (n : ℕ) : l ^ scaleExp l n ≤ (2 * l) ^ n := by
  have h := Nat.factorization_factorial_le_div_pred hl n
  have hl' : l ≤ 2 ^ (l - 1) := by have := Nat.lt_two_pow_self (n := l - 1); omega
  rw [scaleExp, Nat.multiplicity_eq_factorization hl, pow_add, mul_pow, mul_comm]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ (2 ^ (l - 1)) ^ (n / (l - 1)) :=
      (Nat.pow_le_pow_right hl.pos h).trans (Nat.pow_le_pow_left hl' _)
    _ ≤ _ := by
      rw [← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

public lemma clear_eval {l t n d : ℕ} (hl : l.Prime) (ht : 0 < t) {s : ℝ}
    (hs : (n : ℝ) + s = (d : ℝ) / l) :
    ∃ a : ℤ, (l : ℝ) ^ scaleExp l n * (t : ℝ) ^ n * (poly n s).eval (t : ℝ)⁻¹ = a := by
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice (binomial_clear hl d)
  let a (i : ℕ) := (l : ℤ) ^ (scaleExp l n - scaleExp l i) * b i *
    ((2 * n - i).choose n : ℤ) * (t : ℤ) ^ (n - i)
  refine ⟨∑ i ∈ range (n + 1), a i, ?_⟩
  simp only [poly, eval_finsetSum, eval_monomial, mul_sum, Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  have hni := Nat.le_of_lt_succ (mem_range.mp hi)
  have hlp : (l : ℝ) ^ scaleExp l n =
      (l : ℝ) ^ (scaleExp l n - scaleExp l i) * (l : ℝ) ^ scaleExp l i := by
    rw [← pow_add, Nat.sub_add_cancel ((scaleExp_strict hl).monotone hni)]
  have htp : (t : ℝ) ^ (n - i) = (t : ℝ) ^ n * ((t : ℝ)⁻¹) ^ i := by
    rw [inv_pow, pow_sub₀ _ (by positivity) hni]
  have hbi := (hb i).1
  change (l : ℝ) ^ scaleExp l i * _ = _ at hbi
  unfold a term
  push_cast
  rw [hs, ← hbi, hlp, htp]
  ring

private lemma step_bound {l t : ℕ} (hl : 29 ≤ l) (ht : l ^ 2 ≤ t + 1) :
    8 * (200 * t ^ 2) * (10 * l) ^ l ≤ t ^ l := by
  have hlin : 2 * (10 * l) ≤ t := by nlinarith
  have hsq : (10 * l) ^ 2 ≤ 101 * t := by nlinarith
  have h4 : 8 * (200 * t ^ 2) * (10 * l) ^ 4 ≤ 2 ^ (l - 4) * t ^ 4 := by
    calc
      _ = 8 * (200 * t ^ 2) * ((10 * l) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ 8 * (200 * t ^ 2) * (101 * t) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsq _)
      _ = (1600 * 101 ^ 2) * t ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((show 1600 * 101 ^ 2 ≤ 2 ^ 24 by decide).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have he : 4 + (l - 4) = l := by omega
  calc
    _ = 8 * (200 * t ^ 2) * (10 * l) ^ 4 * (10 * l) ^ (l - 4) := by
      rw [mul_assoc (8 * _), ← pow_add, he]
    _ ≤ 2 ^ (l - 4) * t ^ 4 * (10 * l) ^ (l - 4) := Nat.mul_le_mul_right _ h4
    _ = t ^ 4 * (2 * (10 * l)) ^ (l - 4) := by rw [mul_pow 2]; ac_rfl
    _ ≤ t ^ 4 * t ^ (l - 4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin _)
    _ = _ := by rw [← pow_add, he]

-- The first index giving a sufficiently small upper error also keeps
-- the lower error larger than the correction in the Thue equation.
public lemma index {l t U : ℕ} (hl : 29 ≤ l) (ht : l ^ 2 ≤ t + 1) (hu : t + 1 ≤ U) :
    ∃ n : ℕ, 0 < n ∧ 2 * U * (10 * l) ^ n < t ^ (n + 1) ∧ 8 * (200 * t ^ 2) ^ n < U ^ l := by
  let d := 10 * l
  have hd : 2 * d ≤ t := by unfold d; nlinarith
  have hd' : 2 < d := by omega
  have hex : ∃ n : ℕ, 2 * U * d ^ n < t ^ (n + 1) := by
    refine ⟨U, ?_⟩
    calc
      _ < 2 * 2 ^ U * d ^ U := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)) (by positivity)
      _ = 2 * (2 * d) ^ U := by rw [mul_pow 2, mul_assoc]
      _ ≤ t * t ^ U := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hd _)
      _ = _ := (pow_succ' _ _).symm
  let n := Nat.find hex
  have h : 2 * U * d ^ n < t ^ (n + 1) := Nat.find_spec hex
  have hn : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, pow_zero, mul_one, pow_one] at h
    omega
  have hprev : t ^ n ≤ 2 * U * d ^ (n - 1) := by
    have hmin := le_of_not_gt (Nat.find_min hex (show n - 1 < n by omega))
    rwa [Nat.sub_add_cancel hn] at hmin
  have htU : t ^ n < U * d ^ n := by
    refine hprev.trans_lt ?_
    calc
      _ < d * U * d ^ (n - 1) := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hd' (by omega)) (by positivity)
      _ = _ := by rw [mul_comm d U, mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  refine ⟨n, hn, h, Nat.lt_of_mul_lt_mul_right (a := (d ^ n) ^ l) ?_⟩
  calc
    _ ≤ 8 ^ n * (200 * t ^ 2) ^ n * (d ^ n) ^ l := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_self_pow hn.ne' _))
    _ = (8 * (200 * t ^ 2) * d ^ l) ^ n := by rw [pow_right_comm d, ← mul_pow, ← mul_pow]
    _ ≤ (t ^ l) ^ n := Nat.pow_le_pow_left (step_bound hl ht) _
    _ = (t ^ n) ^ l := pow_right_comm _ _ _
    _ < (U * d ^ n) ^ l := Nat.pow_lt_pow_left htU (by omega)
    _ = _ := mul_pow _ _ _

end MetaMathlibExt.NagellLjunggrenStructure.Internal.DiagonalPade
