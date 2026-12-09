/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HurwitzContinuedFractionFourSquares

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums of four squares via Hurwitz complex continued fractions

Proof of Zhaonan Wang and Yingpu Deng, *Finding Sums of Four Squares via Complex
Continued Fractions*, INTEGERS 24 (2024), Article A25 (arXiv:2205.00642), Theorem 1.

Given odd non-square `w` and `2x < w, 2y < w` with `w ∣ x^2 + y^2 + 1`, we prove:
1. All Hurwitz convergents `P_k, Q_k` and remainders `S_k = (x + y i) Q_k - w P_k` are
   Gaussian integers satisfying `P_{k+1} Q_k - Q_{k+1} P_k = (-1)^k` and
   `Q_{k+1} S_k - Q_k S_{k+1} = (-1)^k w`, with `w ∣ normSq S_k + normSq Q_k`.
2. Since `normSq S_k` halves at each legal step, the expansion terminates at some legal `m`
   with `S_m = 0` and `‖Q_m‖ ≥ w > √w`, yielding a unique `n < m` with `‖Q_n‖ ≤ √w < ‖Q_{n+1}‖`.
3. Writing `normSq S_n + normSq Q_n = A w` and `normSq S_{n+1} + normSq Q_{n+1} = B w`
   (`A, B ≥ 1`, `B ≥ 2`), Lakein's bound `norm_sub_hurwitz_convergent_le` at `n` and `n + 1`
   combined with `‖Q_{n+1} S_n - Q_n S_{n+1}‖ = w` rules out `A ≥ 3` and `B ≥ 3` via a
   golden-ratio quadratic inequality, and parity modulo `1 + i` rules out `A = B = 2`,
   forcing `A = 1`.
-/

open Complex

namespace MetaMathlibExt

@[expose] public section

private def IsGaussian (c : ℂ) : Prop :=
  ∃ a b : ℤ, c = (a : ℂ) + (b : ℂ) * I

private lemma isGaussian_zero : IsGaussian 0 :=
  ⟨0, 0, by simp⟩

private lemma isGaussian_one : IsGaussian 1 :=
  ⟨1, 0, by simp⟩

private lemma isGaussian_nat (n : ℕ) : IsGaussian (n : ℂ) :=
  ⟨n, 0, by simp⟩

private lemma isGaussian_add {u v : ℂ} (hu : IsGaussian u) (hv : IsGaussian v) :
    IsGaussian (u + v) := by
  obtain ⟨a, b, rfl⟩ := hu
  obtain ⟨c, d, rfl⟩ := hv
  exact ⟨a + c, b + d, by push_cast; ring⟩

private lemma isGaussian_sub {u v : ℂ} (hu : IsGaussian u) (hv : IsGaussian v) :
    IsGaussian (u - v) := by
  obtain ⟨a, b, rfl⟩ := hu
  obtain ⟨c, d, rfl⟩ := hv
  exact ⟨a - c, b - d, by push_cast; ring⟩

private lemma isGaussian_mul {u v : ℂ} (hu : IsGaussian u) (hv : IsGaussian v) :
    IsGaussian (u * v) := by
  obtain ⟨a, b, rfl⟩ := hu
  obtain ⟨c, d, rfl⟩ := hv
  refine ⟨a * c - b * d, a * d + b * c, ?_⟩
  push_cast
  linear_combination (b : ℂ) * (d : ℂ) * I_sq

private lemma isGaussian_hurwitzDigit (z : ℂ) (k : ℕ) : IsGaussian (hurwitzDigit z k) :=
  ⟨⌊(hurwitzIter z k).re + 1 / 2⌋, ⌊(hurwitzIter z k).im + 1 / 2⌋, rfl⟩

private lemma isGaussian_hurwitzPQ (z : ℂ) (k : ℕ) :
    IsGaussian (hurwitzPQ z k).1.1 ∧ IsGaussian (hurwitzPQ z k).1.2 ∧
      IsGaussian (hurwitzPQ z k).2.1 ∧ IsGaussian (hurwitzPQ z k).2.2 := by
  induction k with
  | zero =>
    exact ⟨isGaussian_one, isGaussian_zero, isGaussian_hurwitzDigit z 0, isGaussian_one⟩
  | succ k ih =>
    obtain ⟨h11, h12, h21, h22⟩ := ih
    refine ⟨h21, h22, ?_, ?_⟩
    · exact isGaussian_add (isGaussian_mul (isGaussian_hurwitzDigit z (k + 1)) h21) h11
    · exact isGaussian_add (isGaussian_mul (isGaussian_hurwitzDigit z (k + 1)) h22) h12

private lemma isGaussian_hurwitzP (z : ℂ) (k : ℕ) : IsGaussian (hurwitzP z k) :=
  (isGaussian_hurwitzPQ z k).2.2.1

private lemma isGaussian_hurwitzQ (z : ℂ) (k : ℕ) : IsGaussian (hurwitzQ z k) :=
  (isGaussian_hurwitzPQ z k).2.2.2

private lemma normSq_gaussian (a b : ℤ) :
    normSq ((a : ℂ) + (b : ℂ) * I) = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  rw [normSq_apply]
  simp only [add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add]
  push_cast
  ring

private lemma isGaussian_normSq_nat {c : ℂ} (hc : IsGaussian c) :
    ∃ m : ℕ, normSq c = (m : ℝ) := by
  obtain ⟨a, b, rfl⟩ := hc
  refine ⟨(a ^ 2 + b ^ 2).toNat, ?_⟩
  rw [normSq_gaussian]
  have hnn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  exact_mod_cast (Int.toNat_of_nonneg hnn).symm

private lemma isGaussian_norm_ge_one {c : ℂ} (hc : IsGaussian c) (hne : c ≠ 0) :
    (1 : ℝ) ≤ ‖c‖ := by
  obtain ⟨m, hm⟩ := isGaussian_normSq_nat hc
  have hpos : 0 < normSq c := normSq_pos.mpr hne
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm, hm0, Nat.cast_zero] at hpos
    exact lt_irrefl 0 hpos
  have h1 : (1 : ℝ) ≤ ‖c‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, hm]
    exact_mod_cast hm_pos
  nlinarith [norm_nonneg c]

private lemma hurwitz_det (z : ℂ) (k : ℕ) :
    hurwitzP z (k + 1) * hurwitzQ z k - hurwitzQ z (k + 1) * hurwitzP z k = (-1) ^ k := by
  induction k with
  | zero =>
    obtain ⟨hP0, hQ0, hP1, hQ1, -, -⟩ := hurwitzPQ_recursion z 0
    rw [hP0, hQ0, hP1, hQ1]
    ring
  | succ k ih =>
    obtain ⟨-, -, -, -, hP, hQ⟩ := hurwitzPQ_recursion z k
    rw [hP, hQ]
    calc (hurwitzDigit z (k + 2) * hurwitzP z (k + 1) + hurwitzP z k) * hurwitzQ z (k + 1) -
          (hurwitzDigit z (k + 2) * hurwitzQ z (k + 1) + hurwitzQ z k) * hurwitzP z (k + 1)
        = -(hurwitzP z (k + 1) * hurwitzQ z k - hurwitzQ z (k + 1) * hurwitzP z k) := by ring
      _ = -((-1) ^ k) := by rw [ih]
      _ = (-1) ^ (k + 1) := by ring

private lemma hurwitz_norm_Q_mono (z : ℂ) {j k : ℕ} (hjk : j ≤ k) (hk : HurwitzLegal z k) :
    ‖hurwitzQ z j‖ ≤ ‖hurwitzQ z k‖ := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    exact le_trans (ih (fun i hi => hk i (Nat.lt_succ_of_lt hi)))
      (le_of_lt (norm_hurwitzQ_lt_succ z k hk))

private lemma hurwitz_Q_ne_zero (z : ℂ) (k : ℕ) (hk : HurwitzLegal z k) :
    hurwitzQ z k ≠ 0 := by
  have h0 : ‖hurwitzQ z 0‖ = 1 := by simp [hurwitzQ, hurwitzPQ]
  have hle := hurwitz_norm_Q_mono z (Nat.zero_le k) hk
  rw [h0] at hle
  exact norm_ne_zero_iff.mp (by linarith)

private lemma hurwitz_normSq_S_step (w x y : ℕ) (hw0 : w ≠ 0) (k : ℕ)
    (hk : HurwitzLegal ((x + y * I) / w) (k + 2)) :
    let z : ℂ := (x + y * I) / w
    2 * normSq ((x + y * I) * hurwitzQ z (k + 1) - w * hurwitzP z (k + 1)) ≤
      normSq ((x + y * I) * hurwitzQ z k - w * hurwitzP z k) := by
  intro z
  have hwC : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw0
  have hSk : (x + y * I) * hurwitzQ z k - w * hurwitzP z k =
      w * (hurwitzQ z k * z - hurwitzP z k) := by
    dsimp only [z]; field_simp [hwC]
  have hSk1 : (x + y * I) * hurwitzQ z (k + 1) - w * hurwitzP z (k + 1) =
      w * (hurwitzQ z (k + 1) * z - hurwitzP z (k + 1)) := by
    dsimp only [z]; field_simp [hwC]
  have hk0 : HurwitzLegal z k := fun j hj => hk j (by omega)
  have hk1 : HurwitzLegal z (k + 1) := fun j hj => hk j (by omega)
  have he0 := (hurwitzQ_mul_sub_hurwitzP z k hk0).1
  have he1 := (hurwitzQ_mul_sub_hurwitzP z (k + 1) hk1).1
  have hrel : hurwitzQ z (k + 1) * z - hurwitzP z (k + 1) =
      -(hurwitzQ z k * z - hurwitzP z k) * (hurwitzIter z (k + 2))⁻¹ := by
    rw [he0, he1, Finset.prod_range_succ, pow_succ, mul_inv_rev]
    ring
  have hiter : hurwitzIter z (k + 2) =
      (hurwitzIter z (k + 1) - hurwitzDigit z (k + 1))⁻¹ := rfl
  have hinv : (hurwitzIter z (k + 2))⁻¹ = hurwitzIter z (k + 1) - hurwitzDigit z (k + 1) := by
    rw [hiter, inv_inv]
  have hround := abs_re_sub_hurwitzRound_le (hurwitzIter z (k + 1))
  have hnsq_le : normSq (hurwitzIter z (k + 1) - hurwitzDigit z (k + 1)) ≤ 1 / 2 := by
    obtain ⟨hr1, hr2⟩ := abs_le.mp hround.1
    obtain ⟨hi1, hi2⟩ := abs_le.mp hround.2
    dsimp only [hurwitzDigit]
    rw [normSq_apply]
    nlinarith
  rw [hSk1, hSk, hrel, hinv, map_mul, map_mul, normSq_neg, map_mul]
  have hnn : 0 ≤ normSq (w : ℂ) * normSq (hurwitzQ z k * z - hurwitzP z k) :=
    mul_nonneg (normSq_nonneg _) (normSq_nonneg _)
  nlinarith

private lemma exists_hurwitz_terminal (w x y : ℕ) (hw0 : w ≠ 0) :
    let z : ℂ := (x + y * I) / w
    ∃ m : ℕ, HurwitzLegal z m ∧ hurwitzIter z m = hurwitzDigit z m := by
  intro z
  by_contra hno
  push Not at hno
  have hall : ∀ k : ℕ, HurwitzLegal z k := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact ih j hlt
      · rw [heq]; exact hno k ih
  have hS_nat : ∀ k, ∃ s : ℕ,
      normSq ((x + y * I) * hurwitzQ z k - w * hurwitzP z k) = (s : ℝ) := fun k =>
    isGaussian_normSq_nat (isGaussian_sub
      (isGaussian_mul ⟨x, y, by simp⟩ (isGaussian_hurwitzQ z k))
      (isGaussian_mul (isGaussian_nat w) (isGaussian_hurwitzP z k)))
  have hS_pos : ∀ k, 0 < normSq ((x + y * I) * hurwitzQ z k - w * hurwitzP z k) := by
    intro k
    have hwC : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw0
    have hSk : (x + y * I) * hurwitzQ z k - w * hurwitzP z k =
        w * (hurwitzQ z k * z - hurwitzP z k) := by
      dsimp only [z]; field_simp [hwC]
    rw [hSk, normSq_pos]
    apply mul_ne_zero hwC
    rw [(hurwitzQ_mul_sub_hurwitzP z k (hall k)).1]
    apply mul_ne_zero (pow_ne_zero k (by norm_num))
    apply inv_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    exact inv_ne_zero (sub_ne_zero.mpr (hall (k + 1) j hj_lt))
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ k ≤
      normSq ((x + y * I) * hurwitzQ z 0 - w * hurwitzP z 0) := by
    intro k
    have hge1 : (1 : ℝ) ≤ normSq ((x + y * I) * hurwitzQ z k - w * hurwitzP z k) := by
      obtain ⟨s, hs⟩ := hS_nat k
      have hpos := hS_pos k
      rw [hs] at hpos ⊢
      have hs1 : 1 ≤ s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        rw [hs0, Nat.cast_zero] at hpos
        exact lt_irrefl 0 hpos
      exact_mod_cast hs1
    have hstep : ∀ j : ℕ,
        (2 : ℝ) ^ j * normSq ((x + y * I) * hurwitzQ z j - w * hurwitzP z j) ≤
          normSq ((x + y * I) * hurwitzQ z 0 - w * hurwitzP z 0) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h2 := hurwitz_normSq_S_step w x y hw0 j (hall (j + 2))
        rw [pow_succ']
        have hpow_nn : (0 : ℝ) ≤ 2 ^ j := by positivity
        nlinarith
    have h1 := hstep k
    have hpow_nn : (0 : ℝ) ≤ 2 ^ k := by positivity
    nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (normSq ((x + y * I) * hurwitzQ z 0 - w * hurwitzP z 0))
  have h2k : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self (n := k)
  linarith [hpow k]

private lemma quad_rule_out_ge_three {A B r s R t : ℝ}
    (hA3 : 3 ≤ A) (hB2 : 2 ≤ B) (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hs0 : 0 ≤ s) (hR0 : 0 ≤ R)
    (hAsum : r ^ 2 + s ^ 2 = A) (hBsum : R ^ 2 + t ^ 2 = B)
    (hrs : r * s ≤ 1) (hdet : s * R - r * t ≤ 1) : False := by
  have hgolden : r ^ 2 + r ≤ 1 := by
    have h1 : r ^ 2 * (3 - r ^ 2) ≤ 1 := by
      have hsq : r ^ 2 * s ^ 2 ≤ 1 := by
        have h0 : 0 ≤ r * s := mul_nonneg (le_of_lt hr0) hs0
        nlinarith [sq_nonneg (1 - r * s)]
      nlinarith
    have hfac : (1 - r - r ^ 2) * (1 + r - r ^ 2) = 1 - r ^ 2 * (3 - r ^ 2) := by ring
    have hpos : 0 < 1 + r - r ^ 2 := by nlinarith
    have hnn : 0 ≤ (1 - r - r ^ 2) * (1 + r - r ^ 2) := by linarith
    nlinarith
  have hgt : 1 + 2 * r * t + r ^ 2 * t ^ 2 < s ^ 2 * R ^ 2 := by
    have hid : s ^ 2 * R ^ 2 - (1 + 2 * r * t + r ^ 2 * t ^ 2) =
        (A - 3) * (B - t ^ 2) + (B - 2) * (3 - r ^ 2) +
          3 * (1 - t ^ 2) + 2 * (1 - r ^ 2 - r * t) := by
      nlinarith
    have h1 : 0 ≤ (A - 3) * (B - t ^ 2) := by nlinarith
    have h2 : 0 ≤ (B - 2) * (3 - r ^ 2) := by nlinarith
    have h3 : 0 < 3 * (1 - t ^ 2) := by nlinarith
    have h4 : 0 ≤ 2 * (1 - r ^ 2 - r * t) := by nlinarith
    linarith
  have hle : s ^ 2 * R ^ 2 ≤ (1 + r * t) ^ 2 := by
    have h1 : s * R ≤ 1 + r * t := by linarith
    have h2 : 0 ≤ s * R := mul_nonneg hs0 hR0
    nlinarith
  nlinarith

private lemma quad_rule_out_B_ge_three {A B r s R t : ℝ}
    (hA2 : 2 ≤ A) (hB3 : 3 ≤ B) (hr0 : 0 < r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hs0 : 0 ≤ s) (hR0 : 0 ≤ R)
    (hAsum : r ^ 2 + s ^ 2 = A) (hBsum : R ^ 2 + t ^ 2 = B)
    (hRt : R * t ≤ 1) (hdet : s * R - r * t ≤ 1) : False := by
  have hgolden : t ^ 2 + t ≤ 1 := by
    have h1 : t ^ 2 * (3 - t ^ 2) ≤ 1 := by
      have hsq : R ^ 2 * t ^ 2 ≤ 1 := by
        have h0 : 0 ≤ R * t := mul_nonneg hR0 ht0
        nlinarith [sq_nonneg (1 - R * t)]
      nlinarith
    have hfac : (1 - t - t ^ 2) * (1 + t - t ^ 2) = 1 - t ^ 2 * (3 - t ^ 2) := by ring
    have hpos : 0 < 1 + t - t ^ 2 := by nlinarith
    have hnn : 0 ≤ (1 - t - t ^ 2) * (1 + t - t ^ 2) := by linarith
    nlinarith
  have hgt : 1 + 2 * r * t + r ^ 2 * t ^ 2 < s ^ 2 * R ^ 2 := by
    have hid : s ^ 2 * R ^ 2 - (1 + 2 * r * t + r ^ 2 * t ^ 2) =
        (B - 3) * (A - r ^ 2) + (A - 2) * (3 - t ^ 2) +
          3 * (1 - r ^ 2) + 2 * (1 - t ^ 2 - r * t) := by
      nlinarith
    have h1 : 0 ≤ (B - 3) * (A - r ^ 2) := by nlinarith
    have h2 : 0 ≤ (A - 2) * (3 - t ^ 2) := by nlinarith
    have h3 : 0 < 3 * (1 - r ^ 2) := by nlinarith
    have h4 : 0 ≤ 2 * (1 - t ^ 2 - r * t) := by nlinarith
    linarith
  have hle : s ^ 2 * R ^ 2 ≤ (1 + r * t) ^ 2 := by
    have h1 : s * R ≤ 1 + r * t := by linarith
    have h2 : 0 ≤ s * R := mul_nonneg hs0 hR0
    nlinarith
  nlinarith

private lemma parity_rule_out_two_two {w x y : ℕ} (hw : Odd w)
    {p₁ p₂ q₁ q₂ p₁' p₂' q₁' q₂' : ℤ} {n : ℕ}
    (hdet : ((p₁' : ℂ) + p₂' * I) * ((q₁ : ℂ) + q₂ * I) -
        ((q₁' : ℂ) + q₂' * I) * ((p₁ : ℂ) + p₂ * I) = (-1) ^ n)
    (hA2 : ((x : ℤ) * q₁ - y * q₂ - w * p₁) ^ 2 + ((x : ℤ) * q₂ + y * q₁ - w * p₂) ^ 2 +
        q₁ ^ 2 + q₂ ^ 2 = 2 * (w : ℤ))
    (hB2 : ((x : ℤ) * q₁' - y * q₂' - w * p₁') ^ 2 + ((x : ℤ) * q₂' + y * q₁' - w * p₂') ^ 2 +
        q₁' ^ 2 + q₂' ^ 2 = 2 * (w : ℤ)) : False := by
  set s₁ : ℤ := (x : ℤ) * q₁ - y * q₂ - w * p₁
  set s₂ : ℤ := (x : ℤ) * q₂ + y * q₁ - w * p₂
  set s₁' : ℤ := (x : ℤ) * q₁' - y * q₂' - w * p₁'
  set s₂' : ℤ := (x : ℤ) * q₂' + y * q₁' - w * p₂'
  have hw_odd : (w : ℤ) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hw
    omega
  -- Extract Re + Im of the determinant identity: odd!
  have hdet_re : p₁' * q₁ - p₂' * q₂ - (q₁' * p₁ - q₂' * p₂) = (-1 : ℤ) ^ n := by
    have h := congr_arg Complex.re hdet
    simp only [sub_re, mul_re, add_re, intCast_re, I_re, mul_zero, intCast_im, I_im, mul_one,
      sub_zero, add_zero, add_im, mul_im, zero_add] at h
    have hpow : (((-1 : ℂ) ^ n).re) = ((-1 : ℤ) ^ n : ℝ) := by
      have : (-1 : ℂ) ^ n = (((-1 : ℤ) ^ n : ℤ) : ℂ) := by
        rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [this, intCast_re]
      push_cast; rfl
    rw [hpow] at h
    exact_mod_cast h
  have hdet_im : p₁' * q₂ + p₂' * q₁ - (q₁' * p₂ + q₂' * p₁) = 0 := by
    have h := congr_arg Complex.im hdet
    simp only [sub_im, mul_im, add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im,
      mul_one, sub_zero, add_zero, add_im, zero_add] at h
    have hpow : (((-1 : ℂ) ^ n).im) = 0 := by
      have : (-1 : ℂ) ^ n = (((-1 : ℤ) ^ n : ℤ) : ℂ) := by
        rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [this, intCast_im]
    rw [hpow] at h
    exact_mod_cast h
  have hpow_odd : ((-1 : ℤ) ^ n) % 2 = 1 := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, pow_mul]; norm_num
    · rw [pow_add, pow_mul]; norm_num
  have hdet_sum : ((p₁' + p₂') * (q₁ + q₂) - (q₁' + q₂') * (p₁ + p₂)) % 2 = 1 := by
    have hid : (p₁' + p₂') * (q₁ + q₂) - (q₁' + q₂') * (p₁ + p₂) =
        (p₁' * q₁ - p₂' * q₂ - (q₁' * p₁ - q₂' * p₂)) +
        (p₁' * q₂ + p₂' * q₁ - (q₁' * p₂ + q₂' * p₁)) + 2 * (p₂' * q₂ - q₂' * p₂) := by ring
    rw [hid, hdet_re, hdet_im]
    omega
  -- Helper: a^2 + b^2 ≡ a + b (mod 2).
  have hsq_mod : ∀ a b : ℤ, (a ^ 2 + b ^ 2) % 2 = (a + b) % 2 := by
    intro a b
    have h1 : (a ^ 2 - a) % 2 = 0 := by
      have : a ^ 2 - a = a * (a - 1) := by ring
      rw [this, Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one a with ha | ha
      · rw [ha]; norm_num
      · have : (a - 1) % 2 = 0 := by omega
        rw [this]; norm_num
    have h2 : (b ^ 2 - b) % 2 = 0 := by
      have : b ^ 2 - b = b * (b - 1) := by ring
      rw [this, Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one b with hb | hb
      · rw [hb]; norm_num
      · have : (b - 1) % 2 = 0 := by omega
        rw [this]; norm_num
    omega
  have hAsum_mod : ((s₁ + s₂) + (q₁ + q₂)) % 2 = 0 := by
    have h1 := hsq_mod s₁ s₂
    have h2 := hsq_mod q₁ q₂
    have h3 : (s₁ ^ 2 + s₂ ^ 2 + q₁ ^ 2 + q₂ ^ 2) % 2 = 0 := by rw [hA2]; omega
    omega
  have hBsum_mod : ((s₁' + s₂') + (q₁' + q₂')) % 2 = 0 := by
    have h1 := hsq_mod s₁' s₂'
    have h2 := hsq_mod q₁' q₂'
    have h3 : (s₁' ^ 2 + s₂' ^ 2 + q₁' ^ 2 + q₂' ^ 2) % 2 = 0 := by rw [hB2]; omega
    omega
  -- Prove q₁ + q₂ is odd (otherwise p₁ + p₂ is also even, contradicting hdet_sum).
  have hq_odd : (q₁ + q₂) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (q₁ + q₂) with hq0 | hq1
    · exfalso
      have hs0 : (s₁ + s₂) % 2 = 0 := by omega
      have hrel : s₁ + s₂ = ((x : ℤ) + y) * (q₁ + q₂) - (w : ℤ) * (p₁ + p₂) - 2 * y * q₂ := by
        dsimp only [s₁, s₂]; ring
      have hp0 : (p₁ + p₂) % 2 = 0 := by
        have hmul : ((w : ℤ) * (p₁ + p₂)) % 2 = 0 := by
          have : (w : ℤ) * (p₁ + p₂) = ((x : ℤ) + y) * (q₁ + q₂) - (s₁ + s₂) - 2 * y * q₂ := by
            linarith
          rw [this]
          have hxq : (((x : ℤ) + y) * (q₁ + q₂)) % 2 = 0 := by
            rw [Int.mul_emod, hq0]; simp
          have h2y : (2 * (y : ℤ) * q₂) % 2 = 0 := by
            rw [mul_assoc]; exact Int.mul_emod_right 2 _
          omega
        rw [Int.mul_emod, hw_odd] at hmul
        omega
      have hm1 : ((p₁' + p₂') * (q₁ + q₂)) % 2 = 0 := by rw [Int.mul_emod, hq0]; simp
      have hm2 : ((q₁' + q₂') * (p₁ + p₂)) % 2 = 0 := by rw [Int.mul_emod, hp0]; simp
      omega
    · exact hq1
  -- Prove q₁' + q₂' is odd by the same argument.
  have hq'_odd : (q₁' + q₂') % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (q₁' + q₂') with hq0 | hq1
    · exfalso
      have hs0 : (s₁' + s₂') % 2 = 0 := by omega
      have hrel : s₁' + s₂' = ((x : ℤ) + y) * (q₁' + q₂') - (w : ℤ) * (p₁' + p₂') -
          2 * y * q₂' := by
        dsimp only [s₁', s₂']; ring
      have hp0 : (p₁' + p₂') % 2 = 0 := by
        have hmul : ((w : ℤ) * (p₁' + p₂')) % 2 = 0 := by
          have : (w : ℤ) * (p₁' + p₂') =
              ((x : ℤ) + y) * (q₁' + q₂') - (s₁' + s₂') - 2 * y * q₂' := by linarith
          rw [this]
          have hxq : (((x : ℤ) + y) * (q₁' + q₂')) % 2 = 0 := by
            rw [Int.mul_emod, hq0]; simp
          have h2y : (2 * (y : ℤ) * q₂') % 2 = 0 := by
            rw [mul_assoc]; exact Int.mul_emod_right 2 _
          omega
        rw [Int.mul_emod, hw_odd] at hmul
        omega
      have hm1 : ((p₁' + p₂') * (q₁ + q₂)) % 2 = 0 := by rw [Int.mul_emod, hp0]; simp
      have hm2 : ((q₁' + q₂') * (p₁ + p₂)) % 2 = 0 := by rw [Int.mul_emod, hq0]; simp
      omega
    · exact hq1
  -- Now q₁ + q₂, s₁ + s₂, q₁' + q₂', s₁' + s₂' are all odd, contradicting
  -- Re(Q_{n+1} S_n - Q_n S_{n+1}) + Im(Q_{n+1} S_n - Q_n S_{n+1}) = (-1)^n w (odd)!
  have hs_odd : (s₁ + s₂) % 2 = 1 := by omega
  have hs'_odd : (s₁' + s₂') % 2 = 1 := by omega
  have hqs_id : (q₁' + q₂') * (s₁ + s₂) - (q₁ + q₂) * (s₁' + s₂') =
      (w : ℤ) * ((p₁' * q₁ - p₂' * q₂ - (q₁' * p₁ - q₂' * p₂)) +
        (p₁' * q₂ + p₂' * q₁ - (q₁' * p₂ + q₂' * p₁))) +
      2 * (q₂' * s₂ - q₂ * s₂') := by
    dsimp only [s₁, s₂, s₁', s₂']; ring
  rw [hdet_re, hdet_im, add_zero] at hqs_id
  have hlhs : ((q₁' + q₂') * (s₁ + s₂) - (q₁ + q₂) * (s₁' + s₂')) % 2 = 0 := by
    have h1 : ((q₁' + q₂') * (s₁ + s₂)) % 2 = 1 := by
      rw [Int.mul_emod, hq'_odd, hs_odd]; norm_num
    have h2 : ((q₁ + q₂) * (s₁' + s₂')) % 2 = 1 := by
      rw [Int.mul_emod, hq_odd, hs'_odd]; norm_num
    omega
  have hrhs : ((w : ℤ) * (-1 : ℤ) ^ n + 2 * (q₂' * s₂ - q₂ * s₂')) % 2 = 1 := by
    have h1 : ((w : ℤ) * (-1 : ℤ) ^ n) % 2 = 1 := by
      rw [Int.mul_emod, hw_odd, hpow_odd]; norm_num
    omega
  rw [hqs_id] at hlhs
  omega

/-- **Sums of four squares via Hurwitz continued fractions.** Let $w$, $x$, $y$ be natural numbers
such that $w$ is odd and not a perfect square, $2x < w$, $2y < w$ and $w$ divides
$x^2 + y^2 + 1$. Expand $z = (x + yi)/w$ by the Hurwitz algorithm, with convergent numerators
$P_n$ and convergent denominators $Q_n$. Then there is exactly one natural number $n$ such that
$n + 1$ is a legal index for $z$, $|Q_n| \le \sqrt{w} < |Q_{n+1}|$, and, if $|Q_n| \ne \sqrt{w}$,
$w = |(x + yi) Q_n - w P_n|^2 + |Q_n|^2$.

When it holds, the last identity is a representation of $w$ as a sum of four squares.

Source: Zhaonan Wang and Yingpu Deng, *Finding Sums of Four Squares via Complex Continued
Fractions*, INTEGERS 24 (2024), Article A25, Theorem 1 (`integers-2024-A25-thm-1`). -/
public theorem hurwitz_four_squares (w x y : ℕ) (hw : Odd w) (hsq : ¬ IsSquare w)
    (hx : 2 * x < w) (hy : 2 * y < w) (hmod : w ∣ x ^ 2 + y ^ 2 + 1) :
    let z : ℂ := (x + y * I) / w
    ∃! n, HurwitzLegal z (n + 1) ∧ ‖hurwitzQ z n‖ ≤ Real.sqrt w ∧
        Real.sqrt w < ‖hurwitzQ z (n + 1)‖ ∧
        (‖hurwitzQ z n‖ ≠ Real.sqrt w →
          (w : ℝ) = normSq ((x + y * I) * hurwitzQ z n - w * hurwitzP z n) +
            normSq (hurwitzQ z n)) := by
  have _ := hx
  have _ := hy
  intro z
  have hw3 : 3 ≤ w := by
    obtain ⟨k, rfl⟩ := hw
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    exact hsq ⟨1, by norm_num⟩
  have hw0 : w ≠ 0 := by omega
  have hw_pos : (0 : ℝ) < w := by positivity
  have hsqrt_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  have h1_lt_sqrt : (1 : ℝ) < Real.sqrt w := by
    rw [Real.lt_sqrt zero_le_one]
    exact_mod_cast (show 1 < w by omega)
  have hsqrt_lt_w : Real.sqrt w < w := by
    rw [Real.sqrt_lt' hw_pos]
    have hw_gt1 : (1 : ℝ) < w := by exact_mod_cast (show 1 < w by omega)
    nlinarith
  -- Step 1: Find the terminal legal index m with z_m = a_m and ‖Q_m‖ ≥ w > √w.
  obtain ⟨m, hm_legal, hm_term⟩ := exists_hurwitz_terminal w x y hw0
  have hQm_ge_w : (w : ℝ) ≤ ‖hurwitzQ z m‖ := by
    have hz_next : hurwitzIter z (m + 1) = 0 := by
      change (hurwitzIter z m - hurwitzDigit z m)⁻¹ = 0
      rw [hm_term, sub_self, inv_zero]
    have herr := (hurwitzQ_mul_sub_hurwitzP z m hm_legal).1
    have hprod0 : (∏ j ∈ Finset.range (m + 1), hurwitzIter z (j + 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self m)) hz_next
    rw [hprod0, inv_zero, mul_zero] at herr
    have hwC : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw0
    have hSm0 : (x + y * I) * hurwitzQ z m = w * hurwitzP z m := by
      have : w * (hurwitzQ z m * z - hurwitzP z m) = 0 := by rw [herr, mul_zero]
      have h1 : (x + y * I) * hurwitzQ z m - w * hurwitzP z m = 0 := by
        have h2 : (x + y * I) * hurwitzQ z m - w * hurwitzP z m =
            w * (hurwitzQ z m * z - hurwitzP z m) := by
          dsimp only [z]; field_simp [hwC]
        rw [h2, this]
      exact sub_eq_zero.mp h1
    obtain ⟨k₀, hk₀⟩ := hmod
    have hk₀C : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2 + 1) = (w : ℂ) * (k₀ : ℂ) := by
      exact_mod_cast hk₀
    set T : ℂ := (k₀ : ℂ) * hurwitzQ z m - ((x : ℂ) - (y : ℂ) * I) * hurwitzP z m
    have hT_gauss : IsGaussian T :=
      isGaussian_sub (isGaussian_mul (isGaussian_nat k₀) (isGaussian_hurwitzQ z m))
        (isGaussian_mul ⟨x, -y, by push_cast; ring⟩ (isGaussian_hurwitzP z m))
    have hQm_eq : hurwitzQ z m = (w : ℂ) * T := by
      have hprod_xy : ((x : ℂ) - (y : ℂ) * I) * ((x : ℂ) + (y : ℂ) * I) =
          (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
        linear_combination -((y : ℂ) ^ 2) * I_sq
      calc hurwitzQ z m
          = ((x : ℂ) ^ 2 + (y : ℂ) ^ 2 + 1) * hurwitzQ z m -
              ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) * hurwitzQ z m := by ring
        _ = (w : ℂ) * (k₀ : ℂ) * hurwitzQ z m -
              ((x : ℂ) - (y : ℂ) * I) * (((x : ℂ) + (y : ℂ) * I) * hurwitzQ z m) := by
            rw [hk₀C, ← hprod_xy]; ring
        _ = (w : ℂ) * (k₀ : ℂ) * hurwitzQ z m -
              ((x : ℂ) - (y : ℂ) * I) * ((w : ℂ) * hurwitzP z m) := by rw [hSm0]
        _ = (w : ℂ) * T := by dsimp only [T]; ring
    have hQm_ne : hurwitzQ z m ≠ 0 := hurwitz_Q_ne_zero z m hm_legal
    have hT_ne : T ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQm_eq; exact hQm_ne hQm_eq
    have hT_ge1 : (1 : ℝ) ≤ ‖T‖ := isGaussian_norm_ge_one hT_gauss hT_ne
    rw [hQm_eq, norm_mul, Complex.norm_natCast]
    nlinarith
  have hQm_gt_sqrt : Real.sqrt w < ‖hurwitzQ z m‖ := lt_of_lt_of_le hsqrt_lt_w hQm_ge_w
  -- Step 2: Existence of n < m with ‖Q_n‖ ≤ √w < ‖Q_{n+1}‖.
  have hex : ∃ n, n < m ∧ ‖hurwitzQ z n‖ ≤ Real.sqrt w ∧ Real.sqrt w < ‖hurwitzQ z (n + 1)‖ := by
    have h0 : ‖hurwitzQ z 0‖ ≤ Real.sqrt w := by
      have : ‖hurwitzQ z 0‖ = 1 := by simp [hurwitzQ, hurwitzPQ]
      linarith
    have hfind : ∀ k ≤ m, Real.sqrt w < ‖hurwitzQ z k‖ →
        ∃ n, n < k ∧ ‖hurwitzQ z n‖ ≤ Real.sqrt w ∧ Real.sqrt w < ‖hurwitzQ z (n + 1)‖ := by
      intro k
      induction k with
      | zero => intro _ hgt; linarith
      | succ k ih =>
        intro hk_le hgt
        by_cases hle : ‖hurwitzQ z k‖ ≤ Real.sqrt w
        · exact ⟨k, Nat.lt_succ_self k, hle, hgt⟩
        · push Not at hle
          obtain ⟨n, hnk, hn1, hn2⟩ := ih (Nat.le_of_succ_le hk_le) hle
          exact ⟨n, Nat.lt_succ_of_lt hnk, hn1, hn2⟩
    exact hfind m le_rfl hQm_gt_sqrt
  obtain ⟨n, hnm, hQn_le, hQn1_gt⟩ := hex
  have hn1_legal : HurwitzLegal z (n + 1) := fun j hj => hm_legal j (by omega)
  have hn_legal : HurwitzLegal z n := fun j hj => hm_legal j (by omega)
  -- Step 3: Prove the four-squares identity for n when ‖Q_n‖ ≠ √w.
  have hfour : ‖hurwitzQ z n‖ ≠ Real.sqrt w →
      (w : ℝ) = normSq ((x + y * I) * hurwitzQ z n - w * hurwitzP z n) +
        normSq (hurwitzQ z n) := by
    intro hneq
    have hQn_lt : ‖hurwitzQ z n‖ < Real.sqrt w := lt_of_le_of_ne hQn_le hneq
    -- Express P_n, Q_n, P_{n+1}, Q_{n+1} as Gaussian integers.
    obtain ⟨p₁, p₂, hp⟩ := isGaussian_hurwitzP z n
    obtain ⟨q₁, q₂, hq⟩ := isGaussian_hurwitzQ z n
    obtain ⟨p₁', p₂', hp'⟩ := isGaussian_hurwitzP z (n + 1)
    obtain ⟨q₁', q₂', hq'⟩ := isGaussian_hurwitzQ z (n + 1)
    -- Show w divides normSq S_k + normSq Q_k in ℤ for both k = n and k = n + 1.
    have hdiv : ∀ (a₁ a₂ b₁ b₂ : ℤ),
        (w : ℤ) ∣ (((x : ℤ) * b₁ - y * b₂ - w * a₁) ^ 2 +
          ((x : ℤ) * b₂ + y * b₁ - w * a₂) ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
      intro a₁ a₂ b₁ b₂
      obtain ⟨k₀, hk₀⟩ := hmod
      have hk₀Z : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + 1 = (w : ℤ) * (k₀ : ℤ) := by exact_mod_cast hk₀
      refine ⟨(k₀ : ℤ) * (b₁ ^ 2 + b₂ ^ 2) + (w : ℤ) * (a₁ ^ 2 + a₂ ^ 2) -
        2 * a₁ * ((x : ℤ) * b₁ - y * b₂) - 2 * a₂ * ((x : ℤ) * b₂ + y * b₁), ?_⟩
      linear_combination (b₁ ^ 2 + b₂ ^ 2) * hk₀Z
    obtain ⟨AZ, hAZ⟩ := hdiv p₁ p₂ q₁ q₂
    obtain ⟨BZ, hBZ⟩ := hdiv p₁' p₂' q₁' q₂'
    have hSn_eq : (x + y * I) * hurwitzQ z n - w * hurwitzP z n =
        (((x : ℤ) * q₁ - y * q₂ - w * p₁ : ℤ) : ℂ) +
        (((x : ℤ) * q₂ + y * q₁ - w * p₂ : ℤ) : ℂ) * I := by
      rw [hq, hp]; push_cast
      linear_combination (y : ℂ) * (q₂ : ℂ) * I_sq
    have hSn1_eq : (x + y * I) * hurwitzQ z (n + 1) - w * hurwitzP z (n + 1) =
        (((x : ℤ) * q₁' - y * q₂' - w * p₁' : ℤ) : ℂ) +
        (((x : ℤ) * q₂' + y * q₁' - w * p₂' : ℤ) : ℂ) * I := by
      rw [hq', hp']; push_cast
      linear_combination (y : ℂ) * (q₂' : ℂ) * I_sq
    have hsumA_R : normSq ((x + y * I) * hurwitzQ z n - w * hurwitzP z n) +
        normSq (hurwitzQ z n) = (AZ : ℝ) * w := by
      rw [hSn_eq, hq, normSq_gaussian, normSq_gaussian]
      have hZ : ((x : ℤ) * q₁ - y * q₂ - w * p₁) ^ 2 +
          ((x : ℤ) * q₂ + y * q₁ - w * p₂) ^ 2 + (q₁ ^ 2 + q₂ ^ 2) = AZ * (w : ℤ) := by
        linarith
      exact_mod_cast hZ
    have hsumB_R : normSq ((x + y * I) * hurwitzQ z (n + 1) - w * hurwitzP z (n + 1)) +
        normSq (hurwitzQ z (n + 1)) = (BZ : ℝ) * w := by
      rw [hSn1_eq, hq', normSq_gaussian, normSq_gaussian]
      have hZ : ((x : ℤ) * q₁' - y * q₂' - w * p₁') ^ 2 +
          ((x : ℤ) * q₂' + y * q₁' - w * p₂') ^ 2 + (q₁' ^ 2 + q₂' ^ 2) = BZ * (w : ℤ) := by
        linarith
      exact_mod_cast hZ
    -- Normalized quantities r, s, R, t.
    set r : ℝ := ‖hurwitzQ z n‖ / Real.sqrt w
    set s : ℝ := ‖(x + y * I) * hurwitzQ z n - w * hurwitzP z n‖ / Real.sqrt w
    set R : ℝ := ‖hurwitzQ z (n + 1)‖ / Real.sqrt w
    set t : ℝ := ‖(x + y * I) * hurwitzQ z (n + 1) - w * hurwitzP z (n + 1)‖ / Real.sqrt w
    have hr0 : 0 < r := div_pos (norm_pos_iff.mpr (hurwitz_Q_ne_zero z n hn_legal)) hsqrt_pos
    have hr1 : r < 1 := (div_lt_one hsqrt_pos).mpr hQn_lt
    have hR1 : 1 < R := (one_lt_div hsqrt_pos).mpr hQn1_gt
    have hs0 : 0 ≤ s := div_nonneg (norm_nonneg _) (le_of_lt hsqrt_pos)
    have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) (le_of_lt hsqrt_pos)
    have hR0 : 0 ≤ R := by linarith
    have hsq_sqrt : (Real.sqrt w) ^ 2 = (w : ℝ) := Real.sq_sqrt (le_of_lt hw_pos)
    have hAsum : r ^ 2 + s ^ 2 = (AZ : ℝ) := by
      dsimp only [r, s]
      rw [div_pow, div_pow, ← add_div, hsq_sqrt, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
        add_comm, hsumA_R, mul_div_cancel_right₀ _ (ne_of_gt hw_pos)]
    have hBsum : R ^ 2 + t ^ 2 = (BZ : ℝ) := by
      dsimp only [R, t]
      rw [div_pow, div_pow, ← add_div, hsq_sqrt, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
        add_comm, hsumB_R, mul_div_cancel_right₀ _ (ne_of_gt hw_pos)]
    -- Lakein's Lemma 2 at n and n + 1 gives r * s ≤ 1 and R * t ≤ 1.
    have hlakein : ∀ k, HurwitzLegal z k →
        ‖hurwitzQ z k‖ * ‖(x + y * I) * hurwitzQ z k - w * hurwitzP z k‖ ≤ (w : ℝ) := by
      intro k hk
      have hQne : hurwitzQ z k ≠ 0 := hurwitz_Q_ne_zero z k hk
      have hQpos : 0 < ‖hurwitzQ z k‖ := norm_pos_iff.mpr hQne
      have hL2 := norm_sub_hurwitz_convergent_le z k hk
      have hwC : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw0
      have hSk : (x + y * I) * hurwitzQ z k - w * hurwitzP z k =
          w * hurwitzQ z k * (z - hurwitzP z k / hurwitzQ z k) := by
        dsimp only [z]
        rw [mul_sub, mul_assoc (w : ℂ) (hurwitzQ z k) (hurwitzP z k / hurwitzQ z k),
          mul_div_cancel₀ _ hQne]
        field_simp [hwC]
        ring
      rw [hSk, norm_mul, norm_mul, Complex.norm_natCast]
      have h1 : ‖hurwitzQ z k‖ ^ 2 * ‖z - hurwitzP z k / hurwitzQ z k‖ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hL2 (pow_nonneg (norm_nonneg (hurwitzQ z k)) 2)
        have hcancel : ‖hurwitzQ z k‖ ^ 2 * (1 / ‖hurwitzQ z k‖ ^ 2) = 1 := by
          field_simp [ne_of_gt hQpos]
        linarith
      nlinarith
    have hrs : r * s ≤ 1 := by
      dsimp only [r, s]
      rw [div_mul_div_comm, ← sq, hsq_sqrt, div_le_one hw_pos]
      exact hlakein n hn_legal
    have hRt : R * t ≤ 1 := by
      dsimp only [R, t]
      rw [div_mul_div_comm, ← sq, hsq_sqrt, div_le_one hw_pos]
      exact hlakein (n + 1) hn1_legal
    have ht1 : t < 1 := by nlinarith
    -- Determinant bound: s * R - r * t ≤ 1.
    have hdet_S : hurwitzQ z (n + 1) * ((x + y * I) * hurwitzQ z n - w * hurwitzP z n) -
        hurwitzQ z n * ((x + y * I) * hurwitzQ z (n + 1) - w * hurwitzP z (n + 1)) =
        (-1) ^ n * (w : ℂ) := by
      have hd := hurwitz_det z n
      calc hurwitzQ z (n + 1) * ((x + y * I) * hurwitzQ z n - w * hurwitzP z n) -
            hurwitzQ z n * ((x + y * I) * hurwitzQ z (n + 1) - w * hurwitzP z (n + 1))
          = (hurwitzP z (n + 1) * hurwitzQ z n - hurwitzQ z (n + 1) * hurwitzP z n) *
              (w : ℂ) := by ring
        _ = (-1) ^ n * (w : ℂ) := by rw [hd]
    have hdet_ineq : s * R - r * t ≤ 1 := by
      have hnorm : ‖hurwitzQ z (n + 1) * ((x + y * I) * hurwitzQ z n - w * hurwitzP z n) -
          hurwitzQ z n * ((x + y * I) * hurwitzQ z (n + 1) - w * hurwitzP z (n + 1))‖ = w := by
        rw [hdet_S, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
      have htri : ‖hurwitzQ z (n + 1)‖ * ‖(x + y * I) * hurwitzQ z n - w * hurwitzP z n‖ -
          ‖hurwitzQ z n‖ * ‖(x + y * I) * hurwitzQ z (n + 1) - w * hurwitzP z (n + 1)‖ ≤ w := by
        rw [← norm_mul, ← norm_mul, ← hnorm]
        exact norm_sub_norm_le _ _
      dsimp only [r, s, R, t]
      rw [div_mul_div_comm, div_mul_div_comm, ← sq, hsq_sqrt, ← sub_div, div_le_one hw_pos]
      linarith
    -- Integer bounds: AZ ≥ 1 and BZ ≥ 2.
    have hAZ_ge1 : 1 ≤ AZ := by
      have hpos : (0 : ℝ) < (AZ : ℝ) := by nlinarith
      exact_mod_cast (Int.lt_of_lt_of_le (by exact_mod_cast hpos) le_rfl : (0 : ℤ) < AZ)
    have hBZ_ge2 : 2 ≤ BZ := by
      have hgt1 : (1 : ℝ) < (BZ : ℝ) := by nlinarith
      have h1 : (1 : ℤ) < BZ := by exact_mod_cast hgt1
      omega
    -- Prove AZ = 1 by ruling out AZ ≥ 3, BZ ≥ 3, and AZ = BZ = 2.
    have hAZ_eq1 : AZ = 1 := by
      by_contra hne1
      have hAZ_ge2 : 2 ≤ AZ := by omega
      by_cases hA3 : 3 ≤ AZ
      · exact quad_rule_out_ge_three (by exact_mod_cast hA3) (by exact_mod_cast hBZ_ge2)
          hr0 hr1 ht0 ht1 hs0 hR0 hAsum hBsum hrs hdet_ineq
      · by_cases hB3 : 3 ≤ BZ
        · exact quad_rule_out_B_ge_three (by exact_mod_cast hAZ_ge2) (by exact_mod_cast hB3)
            hr0 hr1 ht0 ht1 hs0 hR0 hAsum hBsum hRt hdet_ineq
        · have hAeq2 : AZ = 2 := by omega
          have hBeq2 : BZ = 2 := by omega
          have hdet' : ((p₁' : ℂ) + p₂' * I) * ((q₁ : ℂ) + q₂ * I) -
              ((q₁' : ℂ) + q₂' * I) * ((p₁ : ℂ) + p₂ * I) = (-1) ^ n := by
            rw [← hp', ← hq, ← hq', ← hp]
            exact hurwitz_det z n
          rw [hAeq2] at hAZ
          rw [hBeq2] at hBZ
          exact parity_rule_out_two_two hw hdet' (by rw [hAZ]; ring) (by rw [hBZ]; ring)
    rw [hsumA_R, hAZ_eq1, Int.cast_one, one_mul]
  -- Step 4: Assemble existence and uniqueness.
  refine ⟨n, ⟨hn1_legal, hQn_le, hQn1_gt, hfour⟩, ?_⟩
  intro n' ⟨hn'1_legal, hQn'_le, hQn'1_gt, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : n' + 1 ≤ n := hlt
    have hmono := hurwitz_norm_Q_mono z hle hn_legal
    linarith
  · have hle : n + 1 ≤ n' := hgt
    have hmono := hurwitz_norm_Q_mono z hle (fun j hj => hn'1_legal j (Nat.lt_succ_of_lt hj))
    linarith

end

end MetaMathlibExt
