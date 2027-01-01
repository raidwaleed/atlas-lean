/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped ComplexConjugate

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- On the unit circle the lengths of the two factors of 1 - u³ are related.
private theorem phase_lengths {u : ℂ} (hu : ‖u‖ = 1) :
    ‖1 + u + u ^ 2‖ = |3 - ‖1 - u‖ ^ 2| := by
  have hmul : u * conj u = 1 := by rw [Complex.mul_conj', hu]; norm_num
  have he : 1 + u + u ^ 2 = u * ((3 - ‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_pow, ← Complex.mul_conj',
      map_sub, map_one]
    linear_combination (u - 1) * hmul
  rw [he, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]

private theorem lengths_dichotomy {x a d e : ℝ} (hx : 256 ≤ x)
    (ha : x - 1 ≤ a) (ha' : a ≤ x + 1) (hd : 0 ≤ d)
    (he : e = |3 - d ^ 2|) (hde : a * d * e ≤ 2) :
    (a * d ^ 3 ≤ (7 / 20) / x ^ 2 ∧ a ^ 2 * e ^ 3 ≤ 28 * x ^ 2) ∨
    (a * d ^ 3 ≤ 27 / 5 * x ∧ a ^ 2 * e ^ 3 ≤ (7 / 4) / x) := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 ≤ a := by linarith
  have he0 : 0 ≤ e := he.symm ▸ abs_nonneg _
  have ha₁ : a ≤ 257 / 256 * x := by linarith
  have h0 : d * e ≤ 1 / 100 := by
    linarith [mul_le_mul_of_nonneg_right (show 255 ≤ a by linarith) (mul_nonneg hd he0)]
  have h1 : x * d * e ≤ 201 / 100 := by
    linarith [mul_le_mul_of_nonneg_right ha (mul_nonneg hd he0)]
  by_cases hs : d ≤ 1
  · left
    have h2 : 2 ≤ e := by nlinarith [le_abs_self (3 - d ^ 2)]
    have hd' : d ≤ 1 / 100 := by linarith [mul_le_mul_of_nonneg_left h2 hd]
    have h3 : 299 / 100 ≤ e := by nlinarith [le_abs_self (3 - d ^ 2)]
    have he' : e ≤ 3 := by rw [he, abs_le]; constructor <;> nlinarith
    have hxd : x * d ≤ 7 / 10 := by
      linarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hx0.le hd)]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_right _ hx0
      calc
        _ = a * (x * d) ^ 3 := by ring
        _ ≤ (257 / 256 * x) * (7 / 10) ^ 3 := by gcongr
        _ ≤ _ := by linarith
    · calc
        _ ≤ (257 / 256 * x) ^ 2 * 3 ^ 3 := by gcongr
        _ ≤ _ := by nlinarith
  · right
    have he' : e ≤ 1 / 100 := by
      linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hs) he0]
    have h2 := abs_le.mp (he.symm.trans_le he')
    have hd' : d ≤ 7 / 4 := by nlinarith [h2.1]
    have h3 : 17 / 10 ≤ d := by nlinarith [h2.2]
    have hxe : x * e ≤ 6 / 5 := by
      linarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hx0.le he0)]
    constructor
    · calc
        _ ≤ 257 / 256 * x * (7 / 4) ^ 3 := by gcongr
        _ ≤ _ := by linarith
    · rw [le_div_iff₀ hx0]
      calc
        _ ≤ (257 / 256 * x) ^ 2 * e ^ 3 * x := by gcongr
        _ = (257 / 256) ^ 2 * (x * e) ^ 3 := by ring
        _ ≤ (257 / 256) ^ 2 * (6 / 5) ^ 3 := by gcongr
        _ ≤ _ := by norm_num

public theorem prime_cube_local {x : ℝ} {z u : ℂ} (hx : 256 ≤ x) (hz : ‖z‖ = 1)
    (hu : u ^ 3 = ((x : ℂ) - z) / ((x : ℂ) - z⁻¹)) :
    let a := (x : ℂ) - z⁻¹
    (‖a * (1 - u) ^ 3‖ ≤ (7 / 20) / x ^ 2 ∧
      ‖a ^ 2 * (1 + u + u ^ 2) ^ 3‖ ≤ 28 * x ^ 2) ∨
    (‖a * (1 - u) ^ 3‖ ≤ 27 / 5 * x ∧
      ‖a ^ 2 * (1 + u + u ^ 2) ^ 3‖ ≤ (7 / 4) / x) := by
  let a := (x : ℂ) - z⁻¹
  have hx' : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg (by linarith)
  have hz' : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have ha : x - 1 ≤ ‖a‖ := by
    simpa only [hx', hz'] using norm_sub_norm_le (x : ℂ) z⁻¹
  have ha' : ‖a‖ ≤ x + 1 := by
    simpa only [hx', hz'] using norm_sub_le (x : ℂ) z⁻¹
  have hne : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu' : ‖u‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
    rw [← norm_pow, hu, norm_div, one_pow]
    change ‖(x : ℂ) - z‖ / ‖a‖ = 1
    have hc : ‖(x : ℂ) - z‖ = ‖a‖ := by
      rw [← Complex.norm_conj, map_sub, Complex.conj_ofReal, ← Complex.inv_eq_conj hz]
    rw [hc, div_self (norm_ne_zero_iff.mpr hne)]
  have hde : ‖a‖ * ‖1 - u‖ * ‖1 + u + u ^ 2‖ ≤ 2 := by
    have hmul : a * u ^ 3 = (x : ℂ) - z := by rw [hu]; exact mul_div_cancel₀ _ hne
    have heq : a * (1 - u) * (1 + u + u ^ 2) = z - z⁻¹ := by
      rw [show a * (1 - u) * (1 + u + u ^ 2) = a - a * u ^ 3 by ring, hmul]
      unfold a
      ring
    rw [← norm_mul, ← norm_mul, heq]
    apply (norm_sub_le _ _).trans
    rw [hz, hz']; norm_num
  simp only [norm_mul, norm_pow]
  exact lengths_dichotomy hx ha ha' (norm_nonneg _) (phase_lengths hu') hde

end MetaMathlibExt.NagellLjunggrenStructure.Internal
