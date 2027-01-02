/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveLarge
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped ComplexConjugate Real
namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

-- For a nontrivial nth root of unity the shortest chord subtends 2π/n.
public theorem chord {w : ℂ} {n : ℕ} (hn : 5 ≤ n) (hw : w ^ n = 1) (hw1 : w ≠ 1) :
    28 / (5 * (n : ℝ)) ≤ ‖1 - w‖ := by
  have hn' : 5 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hu : ‖w‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : n ≠ 0)).mp
    rw [← norm_pow, hw, norm_one, one_pow]
  have hw' := Complex.norm_mul_exp_arg_mul_I w
  rw [hu, Complex.ofReal_one, one_mul, mul_comm] at hw'
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp
    (show Complex.exp ((n : ℂ) * (Complex.I * w.arg)) = 1 by
      rw [Complex.exp_nat_mul, hw', hw])
  have hmn : m ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_mul] at hm
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0 := (mul_eq_zero.mp hm).resolve_left hne
    rw [h0, Complex.exp_zero] at hw'
    exact hw1 hw'.symm
  have harg : 3 / (n : ℝ) ≤ |w.arg| / 2 := by
    have h := congrArg norm hm
    simp only [norm_mul, Complex.norm_natCast, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul, mul_one, Complex.norm_intCast, Complex.norm_ofNat,
      abs_of_pos Real.pi_pos] at h
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hmn
    rw [div_le_iff₀ hn0]
    nlinarith [Real.pi_gt_three]
  have hsin : 14 / (5 * (n : ℝ)) ≤ Real.sin (|w.arg| / 2) := by
    apply le_trans _ (Real.sin_le_sin_of_le_of_le_pi_div_two
      ((neg_nonpos.mpr Real.pi_div_two_pos.le).trans (by positivity))
      (by linarith [Complex.abs_arg_le_pi w]) harg)
    apply le_trans _ (Real.sin_ge_sub_cube (by positivity : 0 ≤ 3 / (n : ℝ)))
    field_simp
    nlinarith
  have heq : ‖1 - w‖ = 2 * |Real.sin (w.arg / 2)| := by
    conv_lhs => rw [norm_sub_rev, ← hw', Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [heq]
  have hs : Real.sin (|w.arg| / 2) ≤ |Real.sin (w.arg / 2)| := by
    rcases le_total 0 w.arg with h | h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_nonpos h, neg_div, Real.sin_neg]; exact neg_le_abs _
  rw [show (28 : ℝ) / (5 * n) = 2 * (14 / (5 * n)) by ring]
  exact mul_le_mul_of_nonneg_left (hsin.trans hs) (by norm_num)

public theorem unit_pow_gap {u : ℂ} (hu : ‖u‖ = 1) (l : ℕ) :
    ‖1 - u ^ l‖ ≤ l * ‖1 - u‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', show 1 - u * u ^ l = (1 - u) + u * (1 - u ^ l) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hu, Nat.cast_succ]
    linarith

public theorem close_root {X l : ℕ} {z u : ℂ} (hx : 256 ≤ X) (hl : 0 < l) (hz : ‖z‖ = 1)
    (hu : u ^ l = ((X : ℂ) - z) / ((X : ℂ) - z⁻¹)) :
    ‖u‖ = 1 ∧ ∃ w : ℂ, w ^ l = 1 ∧ ‖u - w‖ ≤ 21 / (10 * (l : ℝ) * X) := by
  have hx' : 256 ≤ (X : ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (X : ℝ) := by linarith
  have hl0 : 0 < (l : ℝ) := by positivity
  rw [Complex.inv_eq_conj hz] at hu
  have hr : ‖(X : ℂ) - z‖ = ‖(X : ℂ) - conj z‖ := by
    rw [← Complex.norm_conj ((X : ℂ) - z), map_sub, map_natCast]
  have hn : 0 < ‖(X : ℂ) - z‖ := by
    have h := norm_sub_norm_le (X : ℂ) z
    rw [Complex.norm_natCast, hz] at h
    linarith
  have hu1 : ‖u‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hl.ne').mp
    rw [← norm_pow, hu, norm_div, ← hr, div_self hn.ne', one_pow]
  obtain ⟨w, t, hw, e, ht⟩ := exists_phase (by linarith : 1 < (X : ℝ)) hl hz hu
  have hw1 : ‖w‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hl.ne').mp
    rw [← norm_pow, hw, norm_one, one_pow]
  have ht0 : t.re = 0 := by
    rw [e, norm_mul, hw1, one_mul, Complex.norm_exp, Real.exp_eq_one_iff] at hu1
    exact hu1
  have hi : Complex.I * (t.im : ℂ) = t := by simpa [ht0, mul_comm] using t.re_add_im
  refine ⟨hu1, w, hw, ?_⟩
  rw [e, ← mul_sub_one, norm_mul, hw1, one_mul]
  have hdiff := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t.im)
  rw [hi, Real.norm_eq_abs] at hdiff
  refine hdiff.trans ((Complex.abs_im_le_norm _).trans (ht.trans ?_))
  have : 0 < (X : ℝ) - 1 := by linarith
  field_simp
  linarith

public theorem phase_bounds {r X l : ℕ} {z u : ℂ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hx : 256 ≤ X) (hl : 5 ≤ l) (hz : IsPrimitiveRoot z r)
    (hu : u ^ l = ((X : ℂ) - z) / ((X : ℂ) - z⁻¹)) :
    (5 / ((r : ℝ) * l * X) ≤ ‖1 - u‖ ∧ ‖1 - u‖ ≤ 21 / (10 * (l : ℝ) * X)) ∨
      (11 / (2 * (l : ℝ)) ≤ ‖1 - u‖ ∧ ‖1 - u‖ ≤ 2) := by
  have hx' : 256 ≤ (X : ℝ) := by exact_mod_cast hx
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hx0 : 0 < (X : ℝ) := by linarith
  have hz1 := hz.norm'_eq_one hr.ne_zero
  obtain ⟨hu1, w, hw, hd⟩ := close_root hx (by omega) hz1 hu
  by_cases he : w = 1
  · subst w
    refine Or.inl ⟨?_, by rw [norm_sub_rev]; exact hd⟩
    have hzz := hz.pow_of_coprime 2 (hr.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
    have hc := chord hr5 hzz.pow_eq_one (hzz.ne_one (by omega))
    have hnz : z ≠ 0 := hz.ne_zero hr.ne_zero
    have hd0 : 0 < ‖(X : ℂ) - z⁻¹‖ := by
      have h := norm_sub_norm_le (X : ℂ) z⁻¹
      rw [Complex.norm_natCast, norm_inv, hz1, inv_one] at h
      linarith
    have hdu := unit_pow_gap hu1 l
    rw [hu] at hdu
    have hid : 1 - ((X : ℂ) - z) / ((X : ℂ) - z⁻¹) =
        -(1 - z ^ 2) / z / ((X : ℂ) - z⁻¹) := by
      have hne := norm_pos_iff.mp hd0
      conv_lhs => rw [← div_self hne, ← sub_div, sub_sub_sub_cancel_left]
      congr 1
      field_simp
      ring
    have hs := norm_sub_le (X : ℂ) z⁻¹
    rw [Complex.norm_natCast, norm_inv, hz1, inv_one] at hs
    rw [hid, norm_div, norm_div, norm_neg, hz1, div_one] at hdu
    rw [div_le_iff₀ hd0] at hdu
    have hle := hc.trans (hdu.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
    rw [div_le_iff₀ (by positivity)] at hle ⊢
    have hh := mul_le_mul_of_nonneg_left (show (X : ℝ) + 1 ≤ 11 / 10 * X by linarith)
      (show 0 ≤ (l : ℝ) * ‖1 - u‖ * r by positivity)
    linarith only [hh, hle]
  · refine Or.inr ⟨?_, by simpa only [norm_one, hu1, one_add_one_eq_two] using norm_sub_le 1 u⟩
    have hs := norm_sub_le (1-u) (w-u)
    rw [sub_sub_sub_cancel_right, norm_sub_rev w u] at hs
    have he' : 21 / (10 * (l : ℝ) * X) ≤ 1 / (10 * (l : ℝ)) := by field_simp; linarith
    have hc' := chord hl hw he
    linarith only [hd, hs, he', hc', show (28 : ℝ) / (5*l) = 11/(2*l) + 1/(10*l) by ring]

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
