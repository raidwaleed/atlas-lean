/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenTaylorGap
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private noncomputable def truncation (y a : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (descPochhammer ℝ k).eval a / k.factorial * y ^ (n - k)

-- Expand (y+1)^(n+b) at y and divide by y^b. Since b ≤ 1, the first
-- omitted derivative is nonincreasing on the positive half-line.
private theorem truncation_error {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) (hb' : b ≤ 1) (n : ℕ) :
    |(y + 1) ^ ((n : ℝ) + b) / y ^ b - truncation y (n + b) n| * y ≤ 1 := by
  have he := rpow_expansion_step (x := y + 1) (y := y) (a := (n : ℝ) + b) (s := n)
    (by positivity) hy (by simp) (by linarith) (by push_cast; linarith)
  have hsum : (∑ k ∈ range (n + 1), (descPochhammer ℝ k).eval ((n : ℝ) + b) /
      k.factorial * y ^ ((n : ℝ) + b - k)) = truncation y (n + b) n * y ^ b := by
    rw [truncation, sum_mul]
    apply sum_congr rfl
    intro k hk
    have h : (n : ℝ) + b - k = ((n - k : ℕ) : ℝ) + b := by
      rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hk))]; ring
    rw [h, Real.rpow_add hy, Real.rpow_natCast, mul_assoc]
  simp only [add_sub_cancel_left, one_pow, mul_one, min_eq_left (by linarith : y ≤ y + 1)] at he
  rw [hsum, show (n : ℝ) + b - (n + 1 : ℕ) = b - 1 by push_cast; ring,
    Real.rpow_sub_one hy.ne'] at he
  have hy' := Real.rpow_pos_of_pos hy b
  rw [div_sub' hy'.ne', mul_comm (y ^ b) (truncation _ _ _), abs_div, abs_of_pos hy',
    div_mul_eq_mul_div, div_le_iff₀ hy', one_mul]
  exact (le_div_iff₀ hy).mp he

-- The last coefficient is the only one whose denominator needs the full scale.
private theorem truncation_integer {l j n : ℕ} (hl : l.Prime) (hj : ¬l ∣ j) (Y : ℕ) :
    ∃ b : ℤ, (l : ℝ) ^ scaleExp l n * truncation Y ((j : ℝ) / l) n = b ∧ ¬(l : ℤ) ∣ b := by
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice (binomial_clear hl j)
  let t (k : ℕ) := (l : ℤ) ^ (scaleExp l n - scaleExp l k) * b k * (Y : ℤ) ^ (n - k)
  refine ⟨∑ k ∈ range (n + 1), t k, ?_, ?_⟩
  · rw [truncation, mul_sum, Int.cast_sum]
    apply sum_congr rfl
    intro k hk
    have hd := (scaleExp_strict hl).monotone (Nat.le_of_lt_succ (mem_range.mp hk))
    unfold t
    push_cast
    unfold scaleExp at hd ⊢
    rw [← (hb k).1, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  · have hd : (l : ℤ) ∣ ∑ k ∈ range n, t k := by
      refine dvd_sum fun k hk => ?_
      have hne := Nat.sub_ne_zero_of_lt (scaleExp_strict hl (mem_range.mp hk))
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ hne) _) _
    rw [sum_range_succ, dvd_add_right hd]
    simpa [t] using (hb n).2 hj

-- For prime l and y sufficiently large, the positive l-th root of (y+1)^j / y is
-- separated from every natural number by more than 1/y when j = l*n + 1 and n > 0.
public theorem even_runge_gap {l j n Y : ℕ} (hl : l.Prime) (hn : 0 < n) (hj : j = l * n + 1)
    (hY : 2 * l ^ scaleExp l n < Y) :
    ∃ M : ℝ, 0 < M ∧ M ^ l * Y = ((Y : ℝ) + 1) ^ j ∧ ∀ t : ℕ, 1 < |(t : ℝ) - M| * Y := by
  have hY0 : 0 < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast hl.pos
  have hl0 : 0 < (l : ℝ) := by linarith
  let M := ((Y : ℝ) + 1) ^ ((j : ℝ) / l) / (Y : ℝ) ^ (1 / (l : ℝ))
  refine ⟨M, by unfold M; positivity, ?_, ?_⟩
  · unfold M
    rw [div_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast hY0.le,
      div_mul_cancel₀ _ hl0.ne', div_mul_cancel₀ _ hl0.ne', Real.rpow_one, Real.rpow_natCast,
      div_mul_cancel₀ _ hY0.ne']
  have hnj : ¬l ∣ j := by
    rw [hj]
    intro h
    exact hl.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr h)
  have harg : (j : ℝ) / l = (n : ℝ) + 1 / (l : ℝ) := by
    rw [hj, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, mul_div_cancel_left₀ _ hl0.ne']
  have happrox : |M - truncation Y ((j : ℝ) / l) n| * Y ≤ 1 := by
    unfold M
    rw [harg]
    exact truncation_error hY0 (by positivity) ((div_le_one hl0).mpr hl1) _
  obtain ⟨b, hb, hnb⟩ := truncation_integer (n := n) hl hnj Y
  intro t
  by_contra! ht
  have hdist : |(t : ℝ) - truncation Y ((j : ℝ) / l) n| * Y ≤ 2 := by
    apply (mul_le_mul_of_nonneg_right (abs_sub_le _ M _) hY0.le).trans
    rw [add_mul]
    linarith
  have hlt : |(l : ℝ) ^ scaleExp l n * t - b| < 1 := by
    apply lt_of_mul_lt_mul_right _ hY0.le
    rw [one_mul, ← hb, ← mul_sub, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (l : ℝ) ^ scaleExp l n), mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdist (by positivity))
    rw [mul_comm]
    exact_mod_cast hY
  have hint : |(l : ℤ) ^ scaleExp l n * t - b| < 1 := by exact_mod_cast hlt
  have heq : (l : ℤ) ^ scaleExp l n * t = b := by
    rw [abs_lt] at hint
    omega
  apply hnb
  rw [← heq]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by unfold scaleExp; omega)) _

end MetaMathlibExt.NagellLjunggrenStructure.Internal
