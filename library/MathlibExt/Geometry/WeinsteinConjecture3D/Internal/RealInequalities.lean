/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Real inequalities at a maximum point

Elementary inequalities between the norms `a = |u|`, `b = |w|`, `p`, `q` of the first derivatives
and `s`, `t` of the second derivatives of a solution at a maximum point.
-/

@[expose] public section

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

/- At a maximum of `|u|² + |w|²` this quantity is at most `1 + 11 B² / r`. -/
theorem sq_add_sq_le_of_max {r B a b p q : ℝ} (hr : 0 < r) (hB : 1 ≤ B)
    (h : (2 * p ^ 2 - 2 * r * (1 - a ^ 2 - b ^ 2) * a ^ 2 -
        2 * a * (3 * B * (p + q) + B * (a + b))) +
      (2 * q ^ 2 + 2 * r * (1 + a ^ 2 + b ^ 2) * b ^ 2 -
        2 * b * (3 * B * (p + q) + B * (a + b))) ≤ 0) :
    r * (a ^ 2 + b ^ 2 - 1) ≤ 11 * B ^ 2 := by
  by_contra! hcon
  have hS : 0 < a ^ 2 + b ^ 2 := by
    by_contra! h0
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg B]
  have h1 : -(18 * B ^ 2 * (a ^ 2 + b ^ 2)) ≤
      2 * p ^ 2 + 2 * q ^ 2 - 6 * B * (a + b) * (p + q) := by
    nlinarith [sq_nonneg (p - q), sq_nonneg (p + q - 3 * B * (a + b)),
      mul_nonneg (sq_nonneg B) (sq_nonneg (a - b))]
  have h2 : 2 * B * (a + b) ^ 2 ≤ 4 * B ^ 2 * (a ^ 2 + b ^ 2) := by
    have h3 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have h4 : B ≤ B ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (sq_nonneg (a + b)), sq_nonneg B]
  have h5 : 2 * r * ((a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2 - 1)) ≤ 22 * B ^ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [mul_nonneg hr.le (sq_nonneg b)]
  have h6 : (a ^ 2 + b ^ 2) * (11 * B ^ 2) < (a ^ 2 + b ^ 2) * (r * (a ^ 2 + b ^ 2 - 1)) :=
    mul_lt_mul_of_pos_left hcon hS
  nlinarith

/- At a maximum of `|w|² + (9 B² / r) |u|²`, the quantity `r |w|²` is bounded. -/
theorem mul_sq_le_of_max {r B a b p q : ℝ} (hr : 18 * B ^ 2 ≤ r) (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ha2 : a ≤ 2) (hb2 : b ≤ 2)
    (h : (2 * q ^ 2 + 2 * r * (1 + a ^ 2 + b ^ 2) * b ^ 2 -
        2 * b * (3 * B * (p + q) + B * (a + b))) +
      9 * B ^ 2 / r * (2 * p ^ 2 - 2 * r * (1 - a ^ 2 - b ^ 2) * a ^ 2 -
        2 * a * (3 * B * (p + q) + B * (a + b))) ≤ 0) :
    r * b ^ 2 ≤ 159 * B ^ 2 := by
  have hB0 : 0 < B := by linarith
  have hr0 : 0 < r := by nlinarith
  set k := 9 * B ^ 2 / r with hk
  have hk0 : 0 < k := by positivity
  have hkr : k * r = 9 * B ^ 2 := by rw [hk]; field_simp
  have hk1 : k ≤ 1 / 2 := by
    rw [hk, div_le_div_iff₀ hr0 (by norm_num)]
    linarith
  have hBB : B ≤ B ^ 2 := by nlinarith
  have e1 : 0 ≤ k * p ^ 2 - 6 * B * b * p + r * b ^ 2 := by
    have : k * (k * p ^ 2 - 6 * B * b * p + r * b ^ 2) = (k * p - 3 * B * b) ^ 2 := by
      linear_combination b ^ 2 * hkr
    exact nonneg_of_mul_nonneg_right (by rw [this]; positivity) hk0
  have ha4 : a ^ 2 ≤ 4 := by nlinarith
  have hb4 : b ^ 2 ≤ 4 := by nlinarith
  have e2 : -(18 * B ^ 2) ≤ k * p ^ 2 - 6 * k * B * a * p := by
    have h1 : 0 ≤ k * (p - 3 * B * a) ^ 2 := by positivity
    have h2 : k * (9 * B ^ 2 * a ^ 2) ≤ 1 / 2 * (9 * B ^ 2 * 4) := by
      apply mul_le_mul hk1 _ (by positivity) (by norm_num)
      nlinarith [sq_nonneg B]
    nlinarith
  have e3 : -(9 * B ^ 2 * b ^ 2) ≤ q ^ 2 - 6 * B * b * q := by nlinarith [sq_nonneg (q - 3 * B * b)]
  have e4 : -(9 * B ^ 2) ≤ q ^ 2 - 6 * k * B * a * q := by
    have h1 : k * a ≤ 1 / 2 * 2 := mul_le_mul hk1 ha2 ha (by norm_num)
    have h2 : (k * a) ^ 2 ≤ 1 := by
      have : 0 ≤ k * a := by positivity
      nlinarith
    nlinarith [sq_nonneg (q - 3 * B * (k * a)), mul_le_mul_of_nonneg_left h2 (sq_nonneg B)]
  have e5 : 2 * b * (B * (a + b)) ≤ 16 * B := by
    have : b * (a + b) ≤ 2 * 4 := mul_le_mul hb2 (by linarith) (by positivity) (by norm_num)
    nlinarith
  have e6 : k * (2 * a * (B * (a + b))) ≤ 8 * B := by
    have h1 : a * (a + b) ≤ 2 * 4 := mul_le_mul ha2 (by linarith) (by positivity) (by norm_num)
    have h2 : 2 * a * (B * (a + b)) ≤ 16 * B := by nlinarith
    have h3 := mul_le_mul hk1 h2 (by positivity) (by norm_num)
    linarith
  have e7 : k * (2 * r * (1 - a ^ 2 - b ^ 2) * a ^ 2) ≤ 72 * B ^ 2 := by
    have : k * (2 * r * (1 - a ^ 2 - b ^ 2) * a ^ 2) =
        18 * B ^ 2 * ((1 - a ^ 2 - b ^ 2) * a ^ 2) := by
      linear_combination 2 * (1 - a ^ 2 - b ^ 2) * a ^ 2 * hkr
    rw [this]
    have h1 : (1 - a ^ 2 - b ^ 2) * a ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (a * b), sq_nonneg (a ^ 2)]
    nlinarith [sq_nonneg B]
  have e8 : 0 ≤ 2 * r * (a ^ 2 + b ^ 2) * b ^ 2 := by positivity
  have e9 : 9 * B ^ 2 * b ^ 2 ≤ 36 * B ^ 2 := by nlinarith [sq_nonneg B]
  nlinarith

/- Simplified form of the bound for the rough Laplacian of the first derivatives. -/
theorem laplacian_bound_simplify {r B a b p q s t : ℝ} (hr : 1 ≤ r) (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha2 : a ≤ 2) (hb2 : b ≤ 2) :
    r * (1 + a ^ 2 + b ^ 2) * p + 2 * r * (a * p + b * q) * a +
      (3 * B * (s + t) + 8 * B ^ 2 * (p + q) + 2 * B ^ 2 * (a + b)) +
      (9 * B * p + 18 * B * s + 3 * (2 * r * (a + b) * (p + q) + 2 * r * B * a * b + B) * a +
        6 * (r * (1 + a ^ 2 + b ^ 2) + B) * p) ≤
      150 * B ^ 2 * (r * (p + q) + s + t + r) := by
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hB1 : 1 ≤ B ^ 2 := by nlinarith
  have hS : 1 + a ^ 2 + b ^ 2 ≤ 9 := by nlinarith
  have hS0 : 0 ≤ 1 + a ^ 2 + b ^ 2 := by positivity
  have hrp : p ≤ r * p := by nlinarith
  have hrq : q ≤ r * q := by nlinarith
  have hrp0 : 0 ≤ r * p := by positivity
  have hrq0 : 0 ≤ r * q := by positivity
  have t1 : r * (1 + a ^ 2 + b ^ 2) * p ≤ 9 * (r * p) := by
    nlinarith [mul_le_mul_of_nonneg_right hS hrp0]
  have t2 : 2 * r * (a * p + b * q) * a ≤ 8 * (r * p) + 8 * (r * q) := by
    have h1 : a * a ≤ 4 := by nlinarith
    have h2 : b * a ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hrp0, mul_le_mul_of_nonneg_right h2 hrq0]
  have t3 : 3 * B * (s + t) ≤ 3 * B ^ 2 * (s + t) := by
    nlinarith [mul_le_mul_of_nonneg_right hBB (add_nonneg hs ht)]
  have t4 : 8 * B ^ 2 * (p + q) ≤ 8 * B ^ 2 * (r * p + r * q) := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hrp hrq) (sq_nonneg B)]
  have t5 : 2 * B ^ 2 * (a + b) ≤ 8 * B ^ 2 * r := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : a + b ≤ 4 * r) (sq_nonneg B)]
  have t6 : 9 * B * p ≤ 9 * B ^ 2 * (r * p) := by
    nlinarith [mul_le_mul hBB hrp hp (by positivity)]
  have t7 : 18 * B * s ≤ 18 * B ^ 2 * s := by nlinarith [mul_le_mul_of_nonneg_right hBB hs]
  have t8 : 3 * (2 * r * (a + b) * (p + q) + 2 * r * B * a * b + B) * a ≤
      48 * (r * p + r * q) + 54 * B ^ 2 * r := by
    have h1 : (a + b) * a ≤ 8 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (add_nonneg hrp0 hrq0)
    have h3 : B * a ≤ B ^ 2 * (2 * r) := mul_le_mul hBB (by linarith) ha (by positivity)
    have h4 : a * b * a ≤ 8 := by
      have : a * b ≤ 4 := by nlinarith
      nlinarith [mul_nonneg ha hb]
    have h5 : r * B * (a * b * a) ≤ r * B ^ 2 * 8 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hBB (by linarith)) h4 (by positivity) (by positivity)
    linarith
  have t9 : 6 * (r * (1 + a ^ 2 + b ^ 2) + B) * p ≤ 54 * (r * p) + 6 * B ^ 2 * (r * p) := by
    nlinarith [mul_le_mul_of_nonneg_right hS hrp0, mul_le_mul hBB hrp hp (by positivity)]
  have t10 : r * p + r * q ≤ B ^ 2 * (r * p + r * q) := by
    nlinarith [mul_le_mul_of_nonneg_right hB1 (add_nonneg hrp0 hrq0)]
  have t11 : 0 ≤ B ^ 2 * s := by positivity
  have t12 : 0 ≤ B ^ 2 * (r * p) := by positivity
  have t13 : 0 ≤ B ^ 2 * (r * q) := by positivity
  have t14 : 0 ≤ B ^ 2 * t := by positivity
  have t15 : 0 ≤ B ^ 2 * r := by positivity
  linarith

/- The zeroth-order part of the inequality at a maximum of a combination with `|u|² + |w|²`. -/
private theorem zeroth_order_ge {r B a b p q δ : ℝ} (hr : 1 ≤ r) (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha2 : a ≤ 2) (hb2 : b ≤ 2) (hδ : 0 ≤ δ)
    (haδ : 1 - a ^ 2 ≤ δ) : 1 / 2 * (p + q) ^ 2 - 320 * B ^ 2 - 8 * (δ * r) ≤
      (2 * p ^ 2 - 2 * r * (1 - a ^ 2 - b ^ 2) * a ^ 2 -
          2 * a * (3 * B * (p + q) + B * (a + b))) +
        (2 * q ^ 2 + 2 * r * (1 + a ^ 2 + b ^ 2) * b ^ 2 -
          2 * b * (3 * B * (p + q) + B * (a + b))) := by
  have hBB : B ≤ B ^ 2 := by nlinarith
  have e1 : (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by linarith [sq_nonneg (p - q)]
  have e2 : 6 * B * (a + b) * (p + q) ≤ 1 / 2 * (p + q) ^ 2 + 288 * B ^ 2 := by
    have h7 : (a + b) * (B * (p + q)) ≤ 4 * (B * (p + q)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [sq_nonneg (p + q - 24 * B)]
  have e3 : 2 * B * (a + b) ^ 2 ≤ 32 * B ^ 2 := by
    have h7 : (a + b) ^ 2 ≤ 16 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ B)]
  have e4 : 2 * r * ((1 - a ^ 2 - b ^ 2) * a ^ 2) ≤ 8 * (δ * r) := by
    have h7 : (1 - a ^ 2 - b ^ 2) * a ^ 2 ≤ δ * 4 := by
      have h8 : a ^ 2 ≤ 4 := by nlinarith
      exact (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg b]) (sq_nonneg a)).trans
        (mul_le_mul_of_nonneg_left h8 hδ)
    linarith [mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ 2 * r)]
  have e5 : 0 ≤ r * (1 + a ^ 2 + b ^ 2) * b ^ 2 := by positivity
  linarith

/- For the displayed maximum-point inequality with weight `18 D² + 18 D + 2`, assume `r, B, D ≥ 1`,
`0 ≤ a, b ≤ 2`, `p, q ≥ 0` and `1 - a² ≤ δ` with `δ ≥ 0`. Then `p² + q²` is at most a constant times
`δ r` plus a constant, with both constants depending only on `B, D`. -/
theorem sq_add_sq_le_mul_of_max {r B a b p q s t D δ : ℝ} (hr : 1 ≤ r) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha2 : a ≤ 2) (hb2 : b ≤ 2) (hδ : 0 ≤ δ)
    (haδ : 1 - a ^ 2 ≤ δ)
    (h : (2 * s ^ 2 - 6 * p * (D * (r * (p + q) + s + t + r))) +
      (2 * t ^ 2 - 6 * q * (D * (r * (p + q) + s + t + r))) +
      (18 * D ^ 2 + 18 * D + 2) * r *
        ((2 * p ^ 2 - 2 * r * (1 - a ^ 2 - b ^ 2) * a ^ 2 -
          2 * a * (3 * B * (p + q) + B * (a + b))) +
        (2 * q ^ 2 + 2 * r * (1 + a ^ 2 + b ^ 2) * b ^ 2 -
          2 * b * (3 * B * (p + q) + B * (a + b)))) ≤ 0) :
    p ^ 2 + q ^ 2 ≤ (18 * D ^ 2 + 18 * D + 2) * (320 * B ^ 2 + 8 * (δ * r)) + 3 * D := by
  have h5 := zeroth_order_ge hr hB ha hb hp hq ha2 hb2 hδ haδ
  have hr0 : 0 < r := by linarith
  have hD0 : 0 < D := by linarith
  have hP0 : 0 ≤ p + q := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (2 * p ^ 2 - 2 * r * (1 - a ^ 2 - b ^ 2) * a ^ 2 -
          2 * a * (3 * B * (p + q) + B * (a + b))) +
        (2 * q ^ 2 + 2 * r * (1 + a ^ 2 + b ^ 2) * b ^ 2 -
          2 * b * (3 * B * (p + q) + B * (a + b))) := ⟨_, rfl⟩
  rw [← hQ] at h h5
  obtain ⟨P, hP⟩ : ∃ P, P = p + q := ⟨_, rfl⟩
  have hpq : p ^ 2 + q ^ 2 ≤ P ^ 2 := by rw [hP]; nlinarith [mul_nonneg hp hq]
  rw [← hP] at h h5 hP0
  obtain ⟨k, hk⟩ : ∃ k, k = 18 * D ^ 2 + 18 * D + 2 := ⟨_, rfl⟩
  rw [← hk] at h ⊢
  have hk0 : 0 < k := by rw [hk]; positivity
  have hcomb : 6 * p * (D * (r * P + s + t + r)) + 6 * q * (D * (r * P + s + t + r)) =
      6 * D * P * (s + t) + 6 * D * P * (r * P + r) := by rw [hP]; ring
  have h1 : -(9 * D ^ 2 * P ^ 2) ≤ 2 * s ^ 2 + 2 * t ^ 2 - 6 * D * P * (s + t) := by
    linarith [sq_nonneg (s - t), sq_nonneg (s + t - 3 * D * P)]
  have h2 : 6 * D * P * (r * P + r) ≤ 9 * D * (r * P ^ 2) + 3 * D * r := by
    have h3 : 0 ≤ 3 * D * r * (P - 1) ^ 2 := by positivity
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ k * r)
  have h8 : 9 * D ^ 2 * P ^ 2 ≤ 9 * D ^ 2 * (r * P ^ 2) := by
    have h9 : P ^ 2 ≤ r * P ^ 2 := by linarith [mul_nonneg (sub_nonneg.2 hr) (sq_nonneg P)]
    exact mul_le_mul_of_nonneg_left h9 (by positivity)
  have h7 : k * r * (1 / 2 * P ^ 2) = (9 * D ^ 2 + 9 * D + 1) * (r * P ^ 2) := by rw [hk]; ring
  have h12 : r * P ^ 2 ≤ r * (k * (320 * B ^ 2 + 8 * (δ * r)) + 3 * D) := by linarith
  exact hpq.trans (le_of_mul_le_mul_left h12 hr0)

/- Simplified bound for the rough Laplacian of the first derivatives of `w`. The norms are
nonnegative, `a, b ≤ 2`, `r, B, L ≥ 1`, and `p b`, `q b`, `p / r` and `r b²` are all at most `L`. -/
theorem laplacian_bound_simplify' {r B a b p q s t L : ℝ} (hr : 1 ≤ r) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t) (ha2 : a ≤ 2)
    (hb2 : b ≤ 2) (hpb : p * b ≤ L) (hqb : q * b ≤ L) (hpr : p ≤ L * r) (hbr : r * b ^ 2 ≤ L) :
    r * (1 + a ^ 2 + b ^ 2) * q + 2 * r * (a * p + b * q) * b +
      (3 * B * (s + t) + 8 * B ^ 2 * (p + q) + 2 * B ^ 2 * (a + b)) +
      (9 * B * q + 18 * B * t + 3 * (2 * r * (a + b) * (p + q) + 2 * r * B * a * b + B) * b +
        6 * (r * (1 + a ^ 2 + b ^ 2) + B) * q) ≤
      150 * (B ^ 2 * L) * (r * q + r + s + t) := by
  have hr0 : 0 < r := by linarith
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hB1 : 1 ≤ B ^ 2 := by nlinarith
  have hS : 1 + a ^ 2 + b ^ 2 ≤ 9 := by nlinarith
  have hrq : q ≤ r * q := by nlinarith
  have hrq0 : 0 ≤ r * q := by positivity
  have t1 : r * (1 + a ^ 2 + b ^ 2) * q ≤ 9 * (r * q) := by
    linarith [mul_le_mul_of_nonneg_right hS hrq0]
  have t2 : 2 * r * (a * p + b * q) * b ≤ 8 * (r * L) := by
    have h1 : a * (p * b) ≤ 2 * L := mul_le_mul ha2 hpb (by positivity) (by norm_num)
    have h2 : b * (q * b) ≤ 2 * L := mul_le_mul hb2 hqb (by positivity) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h1 hr0.le, mul_le_mul_of_nonneg_left h2 hr0.le]
  have t3 : 3 * B * (s + t) ≤ 3 * B ^ 2 * (s + t) := by
    linarith [mul_le_mul_of_nonneg_right hBB (add_nonneg hs ht)]
  have t4 : 8 * B ^ 2 * (p + q) ≤ 8 * B ^ 2 * (L * r) + 8 * B ^ 2 * (r * q) := by
    linarith [mul_le_mul_of_nonneg_left (add_le_add hpr hrq) (sq_nonneg B)]
  have t5 : 2 * B ^ 2 * (a + b) ≤ 8 * B ^ 2 * r := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : a + b ≤ 4 * r) (sq_nonneg B)]
  have t6 : 9 * B * q ≤ 9 * B ^ 2 * (r * q) := by
    linarith [mul_le_mul hBB hrq hq (by positivity)]
  have t7 : 18 * B * t ≤ 18 * B ^ 2 * t := by linarith [mul_le_mul_of_nonneg_right hBB ht]
  have t8 : 3 * (2 * r * (a + b) * (p + q) + 2 * r * B * a * b + B) * b ≤
      48 * (r * L) + 12 * (B ^ 2 * L) + 6 * B ^ 2 * r := by
    have h1 : (a + b) * (p * b) ≤ 4 * L :=
      mul_le_mul (by linarith) hpb (by positivity) (by norm_num)
    have h2 : (a + b) * (q * b) ≤ 4 * L :=
      mul_le_mul (by linarith) hqb (by positivity) (by norm_num)
    have h3 : B * b ≤ B ^ 2 * (2 * r) := mul_le_mul hBB (by linarith) hb (by positivity)
    have h4 : B * (a * (r * b ^ 2)) ≤ B ^ 2 * (2 * L) :=
      mul_le_mul hBB (mul_le_mul ha2 hbr (by positivity) (by norm_num)) (by positivity)
        (by positivity)
    linarith [mul_le_mul_of_nonneg_left h1 hr0.le, mul_le_mul_of_nonneg_left h2 hr0.le]
  have t9 : 6 * (r * (1 + a ^ 2 + b ^ 2) + B) * q ≤ 54 * (r * q) + 6 * B ^ 2 * (r * q) := by
    linarith [mul_le_mul_of_nonneg_right hS hrq0, mul_le_mul hBB hrq hq (by positivity)]
  -- compare all coefficients with `B² L`
  have hc1 : 1 ≤ B ^ 2 * L := by nlinarith
  have hc2 : B ^ 2 ≤ B ^ 2 * L := by nlinarith
  have hc3 : L ≤ B ^ 2 * L := by nlinarith
  have k1 : r * q ≤ B ^ 2 * L * (r * q) := by linarith [mul_le_mul_of_nonneg_right hc1 hrq0]
  have k2 : B ^ 2 * (r * q) ≤ B ^ 2 * L * (r * q) := mul_le_mul_of_nonneg_right hc2 hrq0
  have k3 : r * L ≤ B ^ 2 * L * r := by linarith [mul_le_mul_of_nonneg_right hc3 hr0.le]
  have k4 : B ^ 2 * r ≤ B ^ 2 * L * r := mul_le_mul_of_nonneg_right hc2 hr0.le
  have k5 : B ^ 2 * (s + t) ≤ B ^ 2 * L * (s + t) :=
    mul_le_mul_of_nonneg_right hc2 (add_nonneg hs ht)
  have k6 : B ^ 2 * t ≤ B ^ 2 * L * t := mul_le_mul_of_nonneg_right hc2 ht
  have k7 : B ^ 2 * L ≤ B ^ 2 * L * r := by nlinarith
  have k8 : 0 ≤ B ^ 2 * L * s := by positivity
  have k9 : 0 ≤ B ^ 2 * L * t := by positivity
  have k10 : 0 ≤ B ^ 2 * L * (r * q) := by positivity
  have k11 : 0 ≤ B ^ 2 * L * r := by positivity
  linarith

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
