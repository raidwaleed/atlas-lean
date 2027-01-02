/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDiagonalPhases
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDiagonalIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped ComplexConjugate
open Complex (exp)

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- Apply the exponential remainder estimate to either monomial after taking out its phase.
private theorem exp_error {r t d : ℂ} (hr : 1000 ≤ ‖r‖) (hd : ‖d‖ ≤ 8)
    (ht : ‖r * t - d‖ ≤ 1 / 25) : ‖r * (exp t - 1) - d‖ ≤ 1 / 6 := by
  have hrt : ‖r‖ * ‖t‖ ≤ 9 := by
    rw [← norm_mul]
    linarith [norm_le_norm_sub_add (r * t) d]
  have ht' : ‖t‖ ≤ 1 / 100 := by
    linarith [mul_le_mul_of_nonneg_right hr (norm_nonneg t)]
  have hrem := Complex.norm_exp_sub_one_sub_id_le (by linarith : ‖t‖ ≤ 1)
  rw [show r * (exp t - 1) - d = r * (exp t - 1 - t) + (r * t - d) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  calc
    _ ≤ ‖r‖ * ‖t‖ ^ 2 + 1 / 25 := by gcongr
    _ = (‖r‖ * ‖t‖) * ‖t‖ + 1 / 25 := by ring
    _ ≤ 9 * (1 / 100) + 1 / 25 := by gcongr
    _ ≤ _ := by norm_num

private theorem linear_bound {P Q d e : ℂ} {m a : ℝ} (h : ‖P‖ + ‖Q‖ ≤ m)
    (hd : ‖d‖ ≤ a) (he : ‖e‖ ≤ a) : ‖P * d + Q * e‖ ≤ m * a := by
  have ha := (norm_nonneg d).trans hd
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖P‖ * a + ‖Q‖ * a := by gcongr
    _ ≤ m * a := by rw [← add_mul]; gcongr

private theorem monomial_error {r t s d e A B : ℂ} (hr : 1000 ≤ ‖r‖)
    (hd : ‖d‖ ≤ 2) (he : ‖e‖ ≤ 2)
    (ht : ‖r * t - d‖ ≤ 1 / 100) (hs : ‖r * s - e‖ ≤ 1 / 100)
    (h : ‖A‖ + ‖B‖ ≤ 4) :
    ‖A * d + B * e‖ ≤ 8 ∧ ‖r * (exp (A * t + B * s) - 1) - (A * d + B * e)‖ ≤ 1 / 6 := by
  have hde : ‖A * d + B * e‖ ≤ 8 := (linear_bound h hd he).trans (by norm_num)
  refine ⟨hde, exp_error hr hde ?_⟩
  rw [show r * (A * t + B * s) - (A * d + B * e) = A * (r * t - d) + B * (r * s - e) by ring]
  exact (linear_bound h ht hs).trans (by norm_num)

-- At the second place the arguments t, s are replaced by s, -t.
private theorem place_error {r t s d e P Q : ℂ} (hr : 1000 ≤ ‖r‖)
    (hd : ‖d‖ ≤ 2) (he : ‖e‖ ≤ 2)
    (ht : ‖r * t - d‖ ≤ 1 / 100) (hs : ‖r * s - e‖ ≤ 1 / 100)
    (hp : ‖P‖ ≤ 2) (hq : ‖Q‖ = 1) :
    ‖r * (exp (t + 2 * s) - 1)‖ ≤ 10 ∧
    ‖P * (3 * d + e) - Q * (d + 2 * e)‖ ≤ 24 ∧
    ‖r * (P * (exp (3 * t + s) - 1) - Q * (exp (t + 2 * s) - 1)) -
      (P * (3 * d + e) - Q * (d + 2 * e))‖ ≤ 1 / 2 := by
  have ha := monomial_error hr hd he ht hs (show ‖(3 : ℂ)‖ + ‖(1 : ℂ)‖ ≤ 4 by norm_num)
  have hb := monomial_error hr hd he ht hs (show ‖(1 : ℂ)‖ + ‖(2 : ℂ)‖ ≤ 4 by norm_num)
  simp only [one_mul] at ha hb
  have hpq : ‖P‖ + ‖-Q‖ ≤ 3 := by rw [norm_neg, hq]; linarith
  refine ⟨?_, ?_, ?_⟩
  · linarith [hb.1, hb.2, norm_le_norm_sub_add (r * (exp (t + 2 * s) - 1)) (d + 2 * e)]
  · rw [sub_eq_add_neg, ← neg_mul]
    exact (linear_bound hpq ha.1 hb.1).trans (by norm_num)
  · refine le_trans ?_ (show (3 : ℝ) * (1 / 6) ≤ 1 / 2 by norm_num)
    convert linear_bound hpq ha.2 hb.2 using 2
    ring

private theorem product_bound {a b A B : ℂ} (hA : ‖A‖ ≤ 24) (hB : ‖B‖ ≤ 24)
    (ha : ‖a - A‖ ≤ 1 / 2) (hb : ‖b - B‖ ≤ 1 / 2) (h : ‖A‖ * ‖B‖ = 25) :
    ‖a‖ * ‖b‖ ≤ 50 := by
  have ha' : ‖a‖ ≤ ‖A‖ + 1 / 2 := by linarith [norm_le_norm_sub_add a A]
  have hb' : ‖b‖ ≤ ‖B‖ + 1 / 2 := by linarith [norm_le_norm_sub_add b B]
  calc
    _ ≤ (‖A‖ + 1 / 2) * (‖B‖ + 1 / 2) := by gcongr
    _ ≤ 50 := by linarith

public theorem five_diagonal_estimate {X : ℕ} {z u v : ℂ} (hx : 200 ≤ X)
    (ha : Angles X 5 z u v) :
    let r := 5 * (X : ℂ)
    (∃ j, ‖r * mono j 1 2 z u v‖ * ‖r * mono j 1 2 (z ^ 2) v (conj u)‖ ≤ 100) ∨
    (∃ i j k, ‖r * det i j k z u v‖ * ‖r * det i j k (z ^ 2) v (conj u)‖ ≤ 50) := by
  obtain ⟨i, j, k, t, s, ht, hs, hi, hj, hi', hj'⟩ := five_phases hx ha
  let r := 5 * (X : ℂ)
  have hr : 1000 ≤ ‖r‖ := by
    have hx' : 200 ≤ (X : ℝ) := by exact_mod_cast hx
    unfold r
    rw [norm_mul, Complex.norm_natCast]
    norm_num
    linarith
  have hz : ‖z‖ = 1 := ha.hz.norm'_eq_one (by decide)
  have hz' (n : ℕ) : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hd (a : ℂ) (h : ‖a‖ = 1) : ‖conj a - a‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_conj, h]
    norm_num
  have hp (a : ℂ) (h : ‖a‖ = 1) : ‖1 + a‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one, h]
    norm_num
  have hC (n : ℕ) : ‖(z ^ k) ^ n‖ = 1 := by rw [norm_pow, hz', one_pow]
  have hp' : ‖(1 + (z ^ k) ^ 2) * (z ^ k) ^ 2‖ ≤ 2 := by
    rw [norm_mul, hC, mul_one]
    exact hp _ (hC 2)
  have ht' : ‖r * (-t) - -(conj z - z)‖ ≤ 1 / 100 := by
    rw [mul_neg, neg_sub_neg, norm_sub_rev]
    exact ht
  have h₁ := place_error hr (hd z hz) (hd _ (hz' 2)) ht hs (hp _ (hz' k)) (norm_one (α := ℂ))
  have h₂ := place_error hr (hd _ (hz' 2)) (show ‖-(conj z - z)‖ ≤ 2 by
    rw [norm_neg]; exact hd z hz) hs ht' hp' (hC 4)
  simp only [one_mul] at h₁
  simp only [mul_neg, ← sub_eq_add_neg] at h₂
  by_cases h : z ^ k = 1
  · left
    refine ⟨j, ?_⟩
    rw [h, one_pow, one_mul] at hj'
    simp only [mono, zpow_ofNat, pow_one, hj, hj']
    calc
      _ ≤ 10 * 10 := mul_le_mul h₁.1 h₂.1 (norm_nonneg _) (by norm_num)
      _ = (100 : ℝ) := by norm_num
  · right
    refine ⟨i, j, k, ?_⟩
    have hdet : det i j k (z ^ 2) v (conj u) =
        (1 + (z ^ k) ^ 2) * (z ^ k) ^ 2 * (exp (3 * s - t) - 1) -
          (z ^ k) ^ 4 * (exp (s - 2 * t) - 1) := by
      rw [det, hi', hj', pow_right_comm z 2 k]
      ring
    rw [hdet, det, hi, hj]
    have h5 : (z ^ k) ^ 5 = 1 := by rw [pow_right_comm, ha.hz.pow_eq_one, one_pow]
    exact product_bound h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2 (five_leading_norm ha.hz h5 h)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
