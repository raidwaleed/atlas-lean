/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential

/-!
# Bounds on the closed-form cuckoo threshold constants for three and four hash functions

Fountoulakis and Panagiotou give the load threshold of $d$-ary cuckoo hashing, for $d \ge 3$, as
$\xi / (d (1 - e^{-\xi})^{d - 1})$, where $\xi > 0$ solves
$d = \xi (e^{\xi} - 1) / (e^{\xi} - 1 - \xi)$. This file bounds this closed-form number: for every
positive root of the equation, it lies within $0.0005$ of $0.918$ for $d = 3$ and of $0.977$ for
$d = 4$.

## References

* [N. Fountoulakis and K. Panagiotou, *Sharp Load Thresholds for Cuckoo Hashing*
  (arXiv:0910.5147v1, Theorem 1.1, pp. 2–3)][fountoulakis2009sharp]
-/

public section

namespace Cslib.Algorithms.Lean.DAryCuckooHashing

open Real

/-- $e^{2.154} < 8.625$. -/
private theorem exp_two_point_one_five_four_lt : exp (2154 / 1000) < 8625 / 1000 := by
  have hb := exp_bound' (x := 359 / 500) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  rw [show (2154 / 1000 : ℝ) = (3 : ℕ) * (359 / 500) by norm_num, exp_nat_mul]
  refine (pow_le_pow_left₀ (exp_pos _).le hb 3).trans_lt ?_
  norm_num

/-- $e^{3.6} < 37$. -/
private theorem exp_three_point_six_lt : exp (36 / 10) < 37 := by
  have hb := exp_bound' (x := 9 / 10) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  rw [show (36 / 10 : ℝ) = (4 : ℕ) * (9 / 10) by norm_num, exp_nat_mul]
  refine (pow_le_pow_left₀ (exp_pos _).le hb 4).trans_lt ?_
  norm_num

/-- For real numbers $k$, $c$ and $M$ with $k \ge 1$, $k - 1 \le c < k$, $e^c < M$ and
$(k - c) M \le k + (k - 1) c$, every real number $\xi$ with
$(k - \xi) e^{\xi} = k + (k - 1) \xi$ is less than $c$. -/
private theorem lt_of_exp_lt {k c M ξ : ℝ} (hk : 1 ≤ k) (hc : k - 1 ≤ c) (hck : c < k)
    (hM : exp c < M) (h : (k - c) * M ≤ k + (k - 1) * c)
    (hE : (k - ξ) * exp ξ = k + (k - 1) * ξ) : ξ < c := by
  by_contra! hle
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (c - ξ)) (sub_pos.mpr hck).le
  have h2 : k - ξ ≤ (k - c) * exp (c - ξ) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos ξ).le
  rw [mul_assoc, ← exp_add, sub_add_cancel] at h3
  nlinarith [mul_lt_mul_of_pos_left hM (sub_pos.mpr hck)]

/-- For $0 < x \le 2.146$, $3 + 2x < (3 - x) e^x$. -/
private theorem lower_three {x : ℝ} (hx : 0 < x) (hxa : x ≤ 2146 / 1000) :
    3 + 2 * x < (3 - x) * exp x := by
  have hS := sum_le_exp_of_nonneg hx.le 12
  norm_num [Finset.sum_range_succ, Nat.factorial] at hS
  have hk : ∀ k : ℕ, x ^ k ≤ (2146 / 1000) ^ k := fun k => pow_le_pow_left₀ hx.le hxa k
  have hT : 0 < 1 / 2 - (x ^ 2 / 24 + 2 * x ^ 3 / 120 + 3 * x ^ 4 / 720 + 4 * x ^ 5 / 5040 +
      5 * x ^ 6 / 40320 + 6 * x ^ 7 / 362880 + 7 * x ^ 8 / 3628800 + 8 * x ^ 9 / 39916800 +
      x ^ 10 / 39916800) := by
    have := hk 2; have := hk 3; have := hk 4; have := hk 5; have := hk 6; have := hk 7
    have := hk 8; have := hk 9; have := hk 10
    norm_num at *
    linarith
  have h3x : 0 ≤ 3 - x := by linarith
  have hpos := mul_pos (pow_pos hx 2) hT
  nlinarith [mul_le_mul_of_nonneg_left hS h3x]

/-- For $0 < x \le 3.591$, $4 + 3x < (4 - x) e^x$. -/
private theorem lower_four {x : ℝ} (hx : 0 < x) (hxa : x ≤ 3591 / 1000) :
    4 + 3 * x < (4 - x) * exp x := by
  have hS := sum_le_exp_of_nonneg hx.le 16
  norm_num [Finset.sum_range_succ, Nat.factorial] at hS
  have hk : ∀ k : ℕ, x ^ k ≤ (3591 / 1000) ^ k := fun k => pow_le_pow_left₀ hx.le hxa k
  set R : ℝ := x ^ 2 / 120 + 2 * x ^ 3 / 720 + 3 * x ^ 4 / 5040 + 4 * x ^ 5 / 40320 +
      5 * x ^ 6 / 362880 + 6 * x ^ 7 / 3628800 + 7 * x ^ 8 / 39916800 +
      8 * x ^ 9 / 479001600 + 9 * x ^ 10 / 6227020800 + 10 * x ^ 11 / 87178291200 +
      11 * x ^ 12 / 1307674368000 + x ^ 13 / 1307674368000 with hR
  have hRa : R ≤ (3591 / 1000) ^ 2 / 120 + 2 * (3591 / 1000) ^ 3 / 720 +
      3 * (3591 / 1000) ^ 4 / 5040 + 4 * (3591 / 1000) ^ 5 / 40320 +
      5 * (3591 / 1000) ^ 6 / 362880 + 6 * (3591 / 1000) ^ 7 / 3628800 +
      7 * (3591 / 1000) ^ 8 / 39916800 + 8 * (3591 / 1000) ^ 9 / 479001600 +
      9 * (3591 / 1000) ^ 10 / 6227020800 + 10 * (3591 / 1000) ^ 11 / 87178291200 +
      11 * (3591 / 1000) ^ 12 / 1307674368000 + (3591 / 1000) ^ 13 / 1307674368000 := by
    have := hk 2; have := hk 3; have := hk 4; have := hk 5; have := hk 6; have := hk 7
    have := hk 8; have := hk 9; have := hk 10; have := hk 11; have := hk 12; have := hk 13
    rw [hR]
    linarith
  have hc : 0 < 1000 / 3591 + 1 / 6 - R := by
    norm_num at hRa
    linarith
  have hx2 : x ^ 3 * (1000 / 3591) ≤ x ^ 2 := by
    have : x ^ 3 * (1000 / 3591) = x ^ 2 * (x * (1000 / 3591)) := by ring
    rw [this]
    have : x * (1000 / 3591) ≤ 1 := by linarith
    nlinarith [pow_pos hx 2]
  have hpos := mul_pos (pow_pos hx 3) hc
  have h4x : 0 ≤ 4 - x := by linarith
  have hkey : (4 - x) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
      x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800 + x ^ 11 / 39916800 +
      x ^ 12 / 479001600 + x ^ 13 / 6227020800 + x ^ 14 / 87178291200 +
      x ^ 15 / 1307674368000) - (4 + 3 * x) = x ^ 2 + x ^ 3 / 6 - x ^ 3 * R := by
    rw [hR]; ring
  nlinarith [mul_le_mul_of_nonneg_left hS h4x]

/-- **Bounds on the closed-form threshold constants for three and four hash functions.** Write
$e^{t}$ for the real exponential function. For every real number $\xi > 0$ with
$3 = \xi (e^{\xi} - 1) / (e^{\xi} - 1 - \xi)$, the number $c_3^* = \xi / (3 (1 - e^{-\xi})^{2})$
satisfies $|c_3^* - 0.918| < 0.0005$. For every real number $\xi > 0$ with
$4 = \xi (e^{\xi} - 1) / (e^{\xi} - 1 - \xi)$, the number $c_4^* = \xi / (4 (1 - e^{-\xi})^{3})$
satisfies $|c_4^* - 0.977| < 0.0005$.

Source: derived here, after [N. Fountoulakis and K. Panagiotou, *Sharp Load Thresholds for Cuckoo
Hashing* (arXiv:0910.5147v1, Theorem 1.1, pp. 2–3)][fountoulakis2009sharp], for the equation and
the constant. -/
theorem load_threshold_three_four :
    (∀ ξ : ℝ, 0 < ξ → (3 : ℝ) = ξ * (exp ξ - 1) / (exp ξ - 1 - ξ) →
      |ξ / (3 * (1 - exp (-ξ)) ^ 2) - 0.918| < 0.0005) ∧
    ∀ ξ : ℝ, 0 < ξ → (4 : ℝ) = ξ * (exp ξ - 1) / (exp ξ - 1 - ξ) →
      |ξ / (4 * (1 - exp (-ξ)) ^ 3) - 0.977| < 0.0005 := by
  refine ⟨fun ξ hξ h => ?_, fun ξ hξ h => ?_⟩
  · have hden : 0 < exp ξ - 1 - ξ := by linarith [add_one_lt_exp hξ.ne']
    have hE : (3 - ξ) * exp ξ = 3 + (3 - 1) * ξ := by
      field_simp at h
      linarith
    have ha : 2146 / 1000 < ξ := not_le.mp fun hle => by linarith [lower_three hξ hle]
    have hb : ξ < 2154 / 1000 := lt_of_exp_lt (by norm_num) (by norm_num) (by norm_num)
      exp_two_point_one_five_four_lt (by norm_num) hE
    have hexp : 1 - exp (-ξ) = 3 * ξ / (3 + 2 * ξ) := by
      rw [exp_neg, eq_div_of_mul_eq (by linarith : 3 - ξ ≠ 0) ((mul_comm _ _).trans hE)]
      field_simp
      ring
    have hc : ξ / (3 * (1 - exp (-ξ)) ^ 2) = (3 + 2 * ξ) ^ 2 / (27 * ξ) := by
      rw [hexp]
      field_simp
      ring
    rw [hc, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith
  · have hden : 0 < exp ξ - 1 - ξ := by linarith [add_one_lt_exp hξ.ne']
    have hE : (4 - ξ) * exp ξ = 4 + (4 - 1) * ξ := by
      field_simp at h
      linarith
    have ha : 3591 / 1000 < ξ := not_le.mp fun hle => by linarith [lower_four hξ hle]
    have hb : ξ < 36 / 10 := lt_of_exp_lt (by norm_num) (by norm_num) (by norm_num)
      exp_three_point_six_lt (by norm_num) hE
    have hexp : 1 - exp (-ξ) = 4 * ξ / (4 + 3 * ξ) := by
      rw [exp_neg, eq_div_of_mul_eq (by linarith : 4 - ξ ≠ 0) ((mul_comm _ _).trans hE)]
      field_simp
      ring
    have hc : ξ / (4 * (1 - exp (-ξ)) ^ 3) = (4 + 3 * ξ) ^ 3 / (256 * ξ ^ 2) := by
      rw [hexp]
      field_simp
      ring
    rw [hc, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith [mul_pos hξ hξ]

end Cslib.Algorithms.Lean.DAryCuckooHashing
