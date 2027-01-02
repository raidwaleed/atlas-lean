/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDefs
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped ComplexConjugate
open Complex (exp log)

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- Divide off a fifth root close to one, keeping its linear term at scale 5x.
private theorem small_log {x : ℝ} (hx : 200 ≤ x) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℂ, exp t ^ 5 = ((x : ℂ) - z) / ((x : ℂ) - conj z) ∧
      ‖5 * (x : ℂ) * t - (conj z - z)‖ ≤ 1 / 100 := by
  have hx0 : 0 < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  let w := -z / (x : ℂ)
  let a := log (1 + w)
  have hw : ‖w‖ = 1 / x := by
    unfold w
    rw [norm_div, norm_neg, hz, Complex.norm_of_nonneg hx0.le]
  have hw' : ‖w‖ ≤ 1 / 200 := hw.le.trans (one_div_le_one_div_of_le (by norm_num) hx)
  have hw1 : 1 + w ≠ 0 := by
    intro h
    have hn := congrArg norm (show w = -1 by linear_combination h)
    rw [norm_neg, norm_one] at hn
    linarith
  have hxw : (x : ℂ) * w = -z := mul_div_cancel₀ _ hxC
  refine ⟨(a - conj a) / 5, ?_, ?_⟩
  · have he : exp a = 1 + w := Complex.exp_log hw1
    have hu : (x : ℂ) * (1 + w) = x - z := by rw [mul_add, mul_one, hxw, sub_eq_add_neg]
    have hv : (x : ℂ) * conj (1 + w) = x - conj z := by
      simpa only [map_mul, map_sub, Complex.conj_ofReal] using congrArg conj hu
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (5 : ℂ) ≠ 0),
      Complex.exp_sub, Complex.exp_conj, he, ← hu, ← hv, mul_div_mul_left _ _ hxC]
  · have herr : ‖a - w‖ ≤ ‖w‖ ^ 2 := by
      refine (Complex.norm_log_one_add_sub_self_le (by linarith : ‖w‖ < 1)).trans ?_
      have h : (1 - ‖w‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖w‖) (by norm_num : (0 : ℝ) < 2)]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖w‖)]
    have hsmall : ‖(x : ℂ) * (a - w)‖ ≤ 1 / 200 := by
      rw [norm_mul, Complex.norm_of_nonneg hx0.le]
      refine (mul_le_mul_of_nonneg_left herr hx0.le).trans ?_
      calc
        x * ‖w‖ ^ 2 = ‖w‖ := by rw [hw]; field_simp
        _ ≤ _ := hw'
    have heq : 5 * (x : ℂ) * ((a - conj a) / 5) - (conj z - z) =
        (x : ℂ) * (a - w) - conj ((x : ℂ) * (a - w)) := by
      rw [mul_sub (x : ℂ) a w, hxw, map_sub, map_mul, Complex.conj_ofReal, map_neg]
      ring
    rw [heq]
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_conj]
    linarith

-- The remaining phases p, q have p^25 = 1 and q^5 = p^10. Normalize both
-- monomials to have phase one at the first place; at the second, their phases
-- are q/p^7 and its square.
private theorem choose_powers {z p q : ℂ} (hz : IsPrimitiveRoot z 5)
    (hp : (p ^ 5) ^ 5 = 1) (hq : q ^ 5 = (p ^ 5) ^ 2) :
    ∃ i j k : ℕ, z ^ i * p ^ 3 * q = 1 ∧ z ^ j * p * q ^ 2 = 1 ∧
      (z ^ 2) ^ i * q ^ 3 * p⁻¹ = (z ^ k) ^ 2 ∧
      (z ^ 2) ^ j * q * p⁻¹ ^ 2 = (z ^ k) ^ 4 := by
  have p0 : p ≠ 0 := by rintro rfl; norm_num at hp
  have q0 : q ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 2 (pow_ne_zero 5 p0)) (by simpa using hq.symm)
  have h₁ : ((p ^ 3 * q)⁻¹) ^ 5 = 1 := by
    rw [inv_pow, mul_pow, pow_right_comm p 3 5, hq, ← pow_add, hp, inv_one]
  have h₂ : ((p * q ^ 2)⁻¹) ^ 5 = 1 := by
    rw [inv_pow, mul_pow, pow_right_comm q 2 5, hq, ← pow_mul, ← pow_succ', hp, inv_one]
  have h₃ : (q / p ^ 7) ^ 5 = 1 := by
    rw [div_pow, pow_right_comm p 7 5, hq, show 7 = 2 + 5 by decide, pow_add, hp, mul_one,
      div_self (by positivity)]
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one h₁
  obtain ⟨j, -, hj⟩ := hz.eq_pow_of_pow_eq_one h₂
  obtain ⟨k, -, hk⟩ := hz.eq_pow_of_pow_eq_one (ξ := (q / p ^ 7) ^ 3)
    (by rw [pow_right_comm, h₃, one_pow])
  have hsq : (z ^ k) ^ 2 = q / p ^ 7 := by
    rw [hk, ← pow_mul, show 3 * 2 = 5 + 1 by decide, pow_succ, h₃, one_mul]
  refine ⟨i, j, k, ?_, ?_, ?_, ?_⟩
  · rw [hi, mul_assoc, inv_mul_cancel₀ (by positivity)]
  · rw [hj, mul_assoc, inv_mul_cancel₀ (by positivity)]
  · rw [pow_right_comm z 2 i, hi, hsq]
    field_simp
  · rw [pow_right_comm z 2 j, hj, show 4 = 2 * 2 by decide, pow_mul, hsq]
    field_simp
    exact (pow_mul p 5 2).trans hq.symm

public theorem five_phases {X : ℕ} {z u v : ℂ} (hx : 200 ≤ X) (ha : Angles X 5 z u v) :
    ∃ (i j k : ℕ) (t s : ℂ),
      ‖5 * (X : ℂ) * t - (conj z - z)‖ ≤ 1 / 100 ∧
      ‖5 * (X : ℂ) * s - (conj (z ^ 2) - z ^ 2)‖ ≤ 1 / 100 ∧
      z ^ i * u ^ 3 * v = exp (3 * t + s) ∧
      z ^ j * u * v ^ 2 = exp (t + 2 * s) ∧
      (z ^ 2) ^ i * v ^ 3 * conj u = (z ^ k) ^ 2 * exp (3 * s - t) ∧
      (z ^ 2) ^ j * v * conj u ^ 2 = (z ^ k) ^ 4 * exp (s - 2 * t) := by
  have hx' : 200 ≤ (X : ℝ) := by exact_mod_cast hx
  have hz := ha.hz.norm'_eq_one (by decide)
  obtain ⟨t, ht, ht'⟩ := small_log hx' hz
  obtain ⟨s, hs, hs'⟩ := small_log hx' (show ‖z ^ 2‖ = 1 by rw [norm_pow, hz, one_pow])
  simp only [Complex.ofReal_natCast] at ht ht' hs hs'
  obtain ⟨m, -, hu, hv⟩ := ha.pow
  let p := u / exp t
  let q := v / exp s
  have hp : p ^ 5 = z ^ m := by
    unfold p
    rw [div_pow, hu, ← ht, mul_div_cancel_right₀ _ (pow_ne_zero 5 (Complex.exp_ne_zero t))]
  have hq : q ^ 5 = (p ^ 5) ^ 2 := by
    unfold q
    rw [div_pow, hv, ← hs, mul_div_cancel_right₀ _ (pow_ne_zero 5 (Complex.exp_ne_zero s)), hp,
      pow_right_comm]
  obtain ⟨i, j, k, hi, hj, hi', hj'⟩ := choose_powers ha.hz
    (by rw [hp, pow_right_comm, ha.hz.pow_eq_one, one_pow]) hq
  have hup : u = p * exp t := (div_mul_cancel₀ u (Complex.exp_ne_zero t)).symm
  have hvq : v = q * exp s := (div_mul_cancel₀ v (Complex.exp_ne_zero s)).symm
  have h₂ (a : ℂ) : exp (2 * a) = exp a ^ 2 := by
    rw [two_mul, Complex.exp_add, sq]
  have h₃ (a : ℂ) : exp (3 * a) = exp a ^ 3 := by
    rw [show (3 : ℂ) * a = 2 * a + a by ring, Complex.exp_add, h₂, pow_succ (exp a) 2]
  refine ⟨i, j, k, t, s, ht', hs', ?_, ?_, ?_, ?_⟩
  · rw [hup, hvq, Complex.exp_add, h₃]
    calc
      _ = (z ^ i * p ^ 3 * q) * (exp t ^ 3 * exp s) := by ring
      _ = _ := by rw [hi, one_mul]
  · rw [hup, hvq, Complex.exp_add, h₂]
    calc
      _ = (z ^ j * p * q ^ 2) * (exp t * exp s ^ 2) := by ring
      _ = _ := by rw [hj, one_mul]
  · rw [← Complex.inv_eq_conj ha.hu, hup, hvq, Complex.exp_sub, h₃, ← hi', mul_inv_rev,
      div_eq_mul_inv]
    ring
  · rw [← Complex.inv_eq_conj ha.hu, hup, hvq, Complex.exp_sub, h₂, ← hj', mul_inv_rev,
      div_eq_mul_inv, inv_pow]
    ring

end MetaMathlibExt.NagellLjunggrenStructure.Internal
