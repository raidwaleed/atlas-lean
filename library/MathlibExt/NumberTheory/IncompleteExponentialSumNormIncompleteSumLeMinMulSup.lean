/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwistedCompleteExponentialSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import MathlibExt.NumberTheory.IncompleteExponentialSum
public import MathlibExt.NumberTheory.LogarithmicCompletion
public import MathlibExt.NumberTheory.ReciprocalSineSum
public import MathlibExt.NumberTheory.WeightedSineSum
public import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteMonicCubicSumLt
public import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Sqrt

/-!
# Explicit completion bound for incomplete exponential sums

`MetaMathlibExt.norm_incompleteSum_le_min_mul_sup` gives two estimates in terms of the
largest complete twist. One averages shifted intervals before applying Fourier inversion.
The other bounds the sine-ratio weights through the discrete cosine transform.

Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Theorem 1.1.
-/

namespace MetaMathlibExt

open Complex Finset

namespace ExplicitCompletion

open scoped ComplexConjugate

private lemma sum_zmod {M : Type*} [AddCommMonoid M] {p : ℕ} [NeZero p] (F : ZMod p → M) :
    ∑ y : ZMod p, F y = ∑ y ∈ range p, F y := by
  classical
  refine sum_nbij' ZMod.val (fun n => (n : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · exact fun y _ => mem_range.mpr y.val_lt
  · simp
  · simp
  · exact fun n hn => ZMod.val_natCast_of_lt (mem_range.mp hn)
  · simp

private lemma char_nat {p : ℕ} [NeZero p] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod p) = exp (I * ((2 * (Real.pi * n / p) : ℝ) : ℂ)) := by
  rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private lemma sin_pos_fraction {p y : ℕ} (hy : 0 < y) (hyp : y < p) :
    0 < Real.sin (Real.pi * y / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (hy.trans hyp)
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hyp' : (y : ℝ) < p := by exact_mod_cast hyp
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hp]
  exact mul_lt_mul_of_pos_left hyp' Real.pi_pos

/-- The unnormalized Fourier weight of an interval starting at zero. -/
private noncomputable def intervalWeight {p : ℕ} [NeZero p] (N : ℕ) (y : ZMod p) : ℂ :=
  ∑ j ∈ range N, ZMod.stdAddChar ((j : ZMod p) * y)

private lemma intervalWeight_norm_le {p : ℕ} [NeZero p] (N : ℕ) (y : ZMod p) :
    ‖intervalWeight N y‖ ≤ N :=
  (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])

private lemma char_conj {p : ℕ} [NeZero p] (z : ZMod p) :
    conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (AddChar.norm_apply _ _)).symm

private lemma intervalWeight_norm_neg {p : ℕ} [NeZero p] (N : ℕ) (y : ZMod p) :
    ‖intervalWeight N (-y)‖ = ‖intervalWeight N y‖ := by
  rw [← Complex.norm_conj (intervalWeight N y)]
  simp only [intervalWeight, map_sum, char_conj, mul_neg]

private lemma char_distance {p : ℕ} [NeZero p] (y : ℕ) :
    ‖ZMod.stdAddChar (y : ZMod p) - 1‖ = 2 * |Real.sin (Real.pi * y / p)| := by
  rw [char_nat, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma intervalWeight_norm {p : ℕ} [NeZero p] (N y : ℕ) (hy : 0 < y) (hyp : y < p) :
    ‖intervalWeight N (y : ZMod p)‖ =
      |Real.sin (Real.pi * N * y / p)| / |Real.sin (Real.pi * y / p)| := by
  let z : ℂ := ZMod.stdAddChar (y : ZMod p)
  have hpow (n : ℕ) : z ^ n = ZMod.stdAddChar ((n * y : ℕ) : ZMod p) := by
    simp [z, Nat.cast_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hsum : intervalWeight N (y : ZMod p) = ∑ j ∈ range N, z ^ j := by
    apply sum_congr rfl
    intro j _
    simpa only [Nat.cast_mul] using (hpow j).symm
  have hn : ‖z - 1‖ ≠ 0 := by
    dsimp [z]
    rw [char_distance, abs_of_pos (sin_pos_fraction hy hyp)]
    exact mul_ne_zero two_ne_zero (sin_pos_fraction hy hyp).ne'
  rw [hsum, ← mul_div_cancel_right₀ ‖∑ j ∈ range N, z ^ j‖ hn, ← norm_mul, geom_sum_mul, hpow,
    char_distance, char_distance, mul_div_mul_left _ _ two_ne_zero, Nat.cast_mul, ← mul_assoc]

private lemma sum_symmetric {u : ℕ → ℝ} {p m : ℕ} (hp : p = 2 * m + 1)
    (hs : ∀ y ∈ Icc 1 m, u (p - y) = u y) :
    ∑ y ∈ Ico 1 p, u y = 2 * ∑ y ∈ Icc 1 m, u y := by
  rw [← sum_Ico_consecutive u (show 1 ≤ m + 1 by omega) (show m + 1 ≤ p by omega),
    two_mul, Ico_add_one_right_eq_Icc]
  congr 1
  calc
    ∑ y ∈ Ico (m + 1) p, u y = ∑ y ∈ Ico 1 (m + 1), u (p - y) := by
      simpa only [show p + 1 - (m + 1) = m + 1 by omega, Nat.add_sub_cancel] using
        (sum_Ico_reflect u 1 (m := m + 1) (n := p) (by omega)).symm
    _ = _ := by rw [Ico_add_one_right_eq_Icc]; exact sum_congr rfl hs

private lemma sum_sin_even_mul (p : ℕ) (n : ℤ) (t : ℝ)
    (ht : 2 * p * t = (n : ℝ) * (2 * Real.pi) + Real.pi) (hs : Real.sin t ≠ 0) :
    ∑ j ∈ range p, Real.sin (2 * j * t) = Real.cos t / Real.sin t := by
  have htel (m : ℕ) : 2 * Real.sin t * (∑ j ∈ range m, Real.sin (2 * j * t)) =
      Real.cos t - Real.cos ((2 * m - 1) * t) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
        have ha : (2 * ((m : ℝ) + 1) - 1) * t = 2 * m * t + t := by ring
        have hb : (2 * (m : ℝ) - 1) * t = 2 * m * t - t := by ring
        rw [ha, hb, Real.cos_add, Real.cos_sub]
        ring
  have he : Real.cos ((2 * p - 1) * t) = -Real.cos t := by
    rw [show (2 * (p : ℝ) - 1) * t = (Real.pi - t) + n * (2 * Real.pi) by linarith,
      Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
  have hh := htel p
  rw [he] at hh
  apply (eq_div_iff hs).2
  nlinarith

/-- The half-chord length on the unit circle. -/
private noncomputable def chord {p : ℕ} [NeZero p] (z : ZMod p) : ℝ :=
  ‖ZMod.stdAddChar z - 1‖ / 2

private lemma chord_nat {p : ℕ} [NeZero p] (y : ℕ) :
    chord (y : ZMod p) = |Real.sin (Real.pi * y / p)| := by
  rw [chord, char_distance]
  ring

private lemma chord_neg {p : ℕ} [NeZero p] (z : ZMod p) : chord (-z) = chord z := by
  have h : (ZMod.stdAddChar (-z) - 1) = conj (ZMod.stdAddChar z - 1) := by
    rw [map_sub, map_one, char_conj]
  simp only [chord, h, Complex.norm_conj]

private lemma char_re_mul_nat {p : ℕ} [NeZero p] (x y : ℕ) :
    (ZMod.stdAddChar ((x : ZMod p) * (y : ZMod p))).re = Real.cos (2 * Real.pi * x * y / p) := by
  rw [← Nat.cast_mul, char_nat, mul_comm I, Complex.exp_ofReal_mul_I_re, Nat.cast_mul]
  congr 1
  ring

/-- Real Fourier coefficients of the half-chord function. -/
private noncomputable def chordCoeff {p : ℕ} [NeZero p] (z : ZMod p) : ℝ :=
  (ZMod.dft (fun y : ZMod p => (chord y : ℂ)) z).re

private lemma chordCoeff_sum {p : ℕ} [NeZero p] (z : ZMod p) :
    chordCoeff z = ∑ y : ZMod p, chord y * (ZMod.stdAddChar (y * z)).re := by
  rw [chordCoeff, ZMod.dft_apply, ← Complex.reCLM_apply, map_sum]
  simp only [Complex.reCLM_apply, smul_eq_mul, ← char_conj, Complex.mul_re, Complex.conj_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

private lemma chordCoeff_cast {p k : ℕ} [NeZero p] (hp : 1 < p) (hk : k ≤ p / 2) :
    chordCoeff (k : ZMod p) =
      (Real.cos (Real.pi * (1 + 2 * k) / (2 * p)) / Real.sin (Real.pi * (1 + 2 * k) / (2 * p)) +
        Real.cos (Real.pi * (1 - 2 * k) / (2 * p)) /
          Real.sin (Real.pi * (1 - 2 * k) / (2 * p))) / 2 := by
  let a : ℝ := Real.pi * (1 + 2 * (k : ℝ)) / (2 * p)
  let b : ℝ := Real.pi * (1 - 2 * (k : ℝ)) / (2 * p)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hk' : 2 * (k : ℝ) ≤ p := by exact_mod_cast (show 2 * k ≤ p by omega)
  have ha : 0 < a ∧ a < Real.pi := by
    constructor
    · dsimp [a]; positivity
    · dsimp [a]; rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos Real.pi_pos (show 0 < (p : ℝ) - 1 by linarith)]
  have hsum_a := sum_sin_even_mul p (k : ℤ) a (by dsimp [a]; push_cast; field_simp; ring)
    (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
  have hb : Real.sin b ≠ 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simpa [a, b] using (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
    · have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast h
      have hb₁ : 0 < -b := by
        dsimp [b]; rw [← neg_div]; apply div_pos _ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hk₁ Real.pi_pos.le]
      have hb₂ : -b < Real.pi := by
        dsimp [b]; rw [← neg_div, div_lt_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le]
      simpa using (Real.sin_pos_of_pos_of_lt_pi hb₁ hb₂).ne'
  have hsum_b := sum_sin_even_mul p (-(k : ℤ)) b
    (by dsimp [b]; push_cast; field_simp; ring) hb
  change chordCoeff (k : ZMod p) = (Real.cos a / Real.sin a + Real.cos b / Real.sin b) / 2
  rw [chordCoeff_sum, sum_zmod, ← hsum_a, ← hsum_b, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro y hy
  rw [chord_nat, char_re_mul_nat, abs_of_nonneg]
  · rw [show 2 * (y : ℝ) * a = Real.pi * y / p + 2 * Real.pi * y * k / p by dsimp [a]; ring,
      show 2 * (y : ℝ) * b = Real.pi * y / p - 2 * Real.pi * y * k / p by dsimp [b]; ring,
      Real.sin_add, Real.sin_sub]
    ring
  · rcases Nat.eq_zero_or_pos y with rfl | h
    · simp
    · exact (sin_pos_fraction h (mem_range.mp hy)).le

private lemma chordCoeff_neg {p : ℕ} [NeZero p] (z : ZMod p) :
    chordCoeff (-z) = chordCoeff z := by
  simp only [chordCoeff_sum, mul_neg, ← char_conj, Complex.conj_re]

private lemma small_representative {p : ℕ} [NeZero p] (z : ZMod p) :
    ∃ k : ℕ, k ≤ p / 2 ∧ ((k : ZMod p) = z ∨ (k : ZMod p) = -z) := by
  by_cases h : z.val ≤ p / 2
  · exact ⟨z.val, h, Or.inl (ZMod.natCast_zmod_val z)⟩
  · have hz : z ≠ 0 := by intro e; subst z; simp at h
    have : NeZero z := ⟨hz⟩
    refine ⟨(-z).val, ?_, Or.inr (ZMod.natCast_zmod_val _)⟩
    have hp := z.val_lt
    rw [ZMod.val_neg_of_ne_zero]
    omega

private lemma chordCoeff_nat_nonpos {p k : ℕ} [NeZero p] (hp : 1 < p)
    (hk : k ≤ p / 2) (hk₀ : k ≠ 0) : chordCoeff (k : ZMod p) ≤ 0 := by
  rw [chordCoeff_cast hp hk]
  let a : ℝ := Real.pi * (1 + 2 * (k : ℝ)) / (2 * p)
  let b : ℝ := Real.pi * (1 - 2 * (k : ℝ)) / (2 * p)
  change (Real.cos a / Real.sin a + Real.cos b / Real.sin b) / 2 ≤ 0
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hk' : 2 * (k : ℝ) ≤ p := by exact_mod_cast (show 2 * k ≤ p by omega)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk₀
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < Real.pi := by
    dsimp [a]; rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos Real.pi_pos (show 0 < (p : ℝ) - 1 by linarith)]
  have hb₀ : 0 < -b := by
    dsimp [b]; rw [← neg_div]; apply div_pos _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hk₁ Real.pi_pos.le]
  have hb₁ : -b < Real.pi := by
    dsimp [b]; rw [← neg_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le]
  have ha := Real.sin_pos_of_pos_of_lt_pi ha₀ ha₁
  have hb := Real.sin_pos_of_pos_of_lt_pi hb₀ hb₁
  rw [Real.sin_neg] at hb
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  rw [div_add_div _ _ ha.ne'
    (by linarith : Real.sin b ≠ 0)]
  apply div_nonpos_of_nonneg_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))
  rw [show Real.cos a * Real.sin b + Real.sin a * Real.cos b = Real.sin (a + b) by
    rw [Real.sin_add, add_comm]]
  have hab : a + b = Real.pi * (1 : ℕ) / p := by dsimp [a, b]; push_cast; ring
  rw [hab]
  exact (sin_pos_fraction Nat.one_pos hp).le

private lemma chordCoeff_nonpos {p : ℕ} [NeZero p] (hp : 1 < p) {z : ZMod p} (hz : z ≠ 0) :
    chordCoeff z ≤ 0 := by
  obtain ⟨k, hk, he | he⟩ := small_representative z
  · rw [← he]
    exact chordCoeff_nat_nonpos hp hk (fun h => hz (by simpa [h] using he.symm))
  · rw [← chordCoeff_neg z, ← he]
    exact chordCoeff_nat_nonpos hp hk (fun h => hz (by simpa [h] using he.symm))

private lemma chord_expansion {p : ℕ} [NeZero p] (x : ZMod p) :
    (p : ℝ) * chord x =
      ∑ z : ZMod p, (-chordCoeff z) * (1 - (ZMod.stdAddChar (z * x)).re) := by
  let w (y : ZMod p) : ℂ := chord y
  let C (z : ZMod p) := ZMod.dft w z
  have hinv (y : ZMod p) :
      (∑ z : ZMod p, ZMod.stdAddChar (z * y) * C z) = (p : ℂ) * w y := by
    calc
      _ = ZMod.dft (ZMod.dft w) (-y) := by
        rw [ZMod.dft_apply]
        simp only [C, mul_neg, neg_neg, smul_eq_mul]
      _ = _ := by simpa only [neg_neg, smul_eq_mul] using congrFun (ZMod.dft_dft w) (-y)
  have htotal : ∑ z : ZMod p, chordCoeff z = 0 := by
    have h := congrArg reCLM (hinv 0)
    simpa [w, C, chordCoeff, chord, map_sum] using h
  have hpair (z : ZMod p) : (ZMod.stdAddChar (z * x) * C z +
      ZMod.stdAddChar (z * -x) * C z).re =
      2 * (ZMod.stdAddChar (z * x)).re * chordCoeff z := by
    rw [mul_neg, ← char_conj]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, chordCoeff, C, w]
    ring
  have h := congrArg reCLM (congrArg₂ (· + ·) (hinv x) (hinv (-x)))
  simp only [← sum_add_distrib, map_sum, Complex.reCLM_apply, hpair, Complex.add_re,
    Complex.mul_re, w, chord_neg, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.natCast_re] at h
  simp_rw [mul_assoc (2 : ℝ), ← mul_sum] at h
  simp only [neg_mul, mul_sub, mul_one, sum_neg_distrib, sum_sub_distrib, htotal]
  simp_rw [mul_comm (chordCoeff _)]
  linarith

/-- The cosine transform of the cosecant weights, with the zero residue omitted. -/
private noncomputable def cosecantCos {p : ℕ} [NeZero p] (z : ZMod p) : ℝ :=
  ∑ y ∈ Ico 1 p,
    (ZMod.stdAddChar ((y : ZMod p) * z)).re / Real.sin (Real.pi * y / p)

private lemma cosecantCos_neg {p : ℕ} [NeZero p] (z : ZMod p) :
    cosecantCos (-z) = cosecantCos z := by
  simp only [cosecantCos, mul_neg, ← char_conj, Complex.conj_re]

private lemma cosecantCos_step {p k : ℕ} [NeZero p] (hk : 2 * k + 1 < p) :
    cosecantCos (k : ZMod p) - cosecantCos ((k + 1 : ℕ) : ZMod p) =
      2 * (Real.cos (Real.pi * (2 * k + 1) / (2 * p)) /
        Real.sin (Real.pi * (2 * k + 1) / (2 * p))) := by
  let t : ℝ := Real.pi * (2 * (k : ℝ) + 1) / (2 * p)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hk' : 2 * (k : ℝ) + 1 < p := by exact_mod_cast hk
  have ht : 0 < t ∧ t < Real.pi / 2 := by
    refine ⟨by dsimp [t]; positivity, ?_⟩
    dsimp [t]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hk' Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hgeom := sum_sin_even_mul p k t (by dsimp [t]; push_cast; field_simp) hsin.ne'
  rw [sum_range_eq_add_Ico _ (by omega : 0 < p), Nat.cast_zero, mul_zero, zero_mul,
    Real.sin_zero, zero_add] at hgeom
  change cosecantCos (k : ZMod p) - cosecantCos ((k + 1 : ℕ) : ZMod p) =
    2 * (Real.cos t / Real.sin t)
  rw [cosecantCos, cosecantCos, ← sum_sub_distrib, ← hgeom, mul_sum]
  apply sum_congr rfl
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := mem_Ico.mp hy
  rw [char_re_mul_nat, char_re_mul_nat, ← sub_div, Real.cos_sub_cos, Nat.cast_add, Nat.cast_one,
    show (2 * Real.pi * (y : ℝ) * k / p + 2 * Real.pi * y * (k + 1) / p) / 2 =
      2 * y * t by dsimp [t]; ring,
    show (2 * Real.pi * (y : ℝ) * k / p - 2 * Real.pi * y * (k + 1) / p) / 2 =
      -(Real.pi * y / p) by ring, Real.sin_neg]
  rw [show -2 * Real.sin (2 * (y : ℝ) * t) * -Real.sin (Real.pi * y / p) =
      (2 * Real.sin (2 * y * t)) * Real.sin (Real.pi * y / p) by ring,
    mul_div_cancel_right₀ _ (sin_pos_fraction hy₁ hy₂).ne']

private lemma cosecantCos_gap {p m : ℕ} [NeZero p] (hp : p = 2 * m + 1) (z : ZMod p) :
    cosecantCos (0 : ZMod p) - cosecantCos z ≤
      2 * ∑ j ∈ range m, Real.cos (Real.pi * (2 * j + 1) / (2 * p)) /
        Real.sin (Real.pi * (2 * j + 1) / (2 * p)) := by
  let c (j : ℕ) := Real.cos (Real.pi * (2 * j + 1) / (2 * p)) /
    Real.sin (Real.pi * (2 * j + 1) / (2 * p))
  have htel (k : ℕ) (hk : k ≤ m) :
      cosecantCos (0 : ZMod p) - cosecantCos (k : ZMod p) = 2 * ∑ j ∈ range k, c j := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [sum_range_succ, mul_add, ← ih (by omega)]
        have hs := cosecantCos_step (p := p) (k := k) (by omega)
        linarith
  have hnonneg (j : ℕ) (hj : j ∈ range m) : 0 ≤ c j := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hj' : 2 * (j : ℝ) + 1 ≤ p := by exact_mod_cast (show 2 * j + 1 ≤ p by
      have := mem_range.mp hj
      omega)
    let t : ℝ := Real.pi * (2 * (j : ℝ) + 1) / (2 * p)
    have ht : 0 < t := by dsimp [t]; positivity
    have htp : t ≤ Real.pi / 2 := by
      dsimp [t]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hj' Real.pi_pos.le]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], htp⟩)
      (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])).le
  obtain ⟨k, hk, he⟩ := small_representative z
  have hkm : k ≤ m := by omega
  have hcos : cosecantCos z = cosecantCos (k : ZMod p) := by
    rcases he with h | h
    · rw [h]
    · rw [h, cosecantCos_neg]
  rw [hcos, htel k hkm]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono hkm) (fun j hj _ => hnonneg j hj)) (by norm_num)

private lemma chord_weighted_sum {p m : ℕ} [NeZero p] (hp : p = 2 * m + 1) (hm : 1 ≤ m)
    (B : ℕ) :
    (∑ y ∈ Ico 1 p, |Real.sin (Real.pi * B * y / p)| / |Real.sin (Real.pi * y / p)|) ≤
      (2 / Real.pi) *
        (2 * ∑ j ∈ range m, Real.cos (Real.pi * (2 * j + 1) / (2 * p)) /
          Real.sin (Real.pi * (2 * j + 1) / (2 * p))) := by
  let A : ZMod p → ℝ := cosecantCos
  let K : ℝ := 2 * ∑ j ∈ range m, Real.cos (Real.pi * (2 * j + 1) / (2 * p)) /
    Real.sin (Real.pi * (2 * j + 1) / (2 * p))
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hCoeffSum : ∑ z ∈ (univ : Finset (ZMod p)).erase 0, -chordCoeff z =
      chordCoeff (0 : ZMod p) := by
    have h := congrArg reCLM (congrFun (ZMod.dft_dft (fun y : ZMod p => (chord y : ℂ))) 0)
    simp only [ZMod.dft_apply_zero, Complex.reCLM_apply, map_sum, smul_eq_mul, neg_zero,
      chord, AddChar.map_zero_eq_one, sub_self, norm_zero, zero_div, Complex.ofReal_zero,
      mul_zero] at h
    change (∑ z : ZMod p, chordCoeff z) = 0 at h
    rw [← sum_erase_add univ _ (mem_univ (0 : ZMod p)), ← neg_eq_iff_add_eq_zero,
      ← sum_neg_distrib] at h
    exact h
  have hCoeffZero : chordCoeff (0 : ZMod p) ≤ 2 * p / Real.pi := by
    have h := chordCoeff_cast (p := p) (k := 0) (by omega) (by omega)
    simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero, mul_one, ← two_mul] at h
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    rw [mul_div_cancel_left₀ _ htwo] at h
    let t : ℝ := Real.pi / (2 * p)
    have ht : 0 < t := by dsimp [t]; positivity
    have ht' : t < Real.pi / 2 := by
      dsimp [t]
      rw [div_lt_iff₀ (by positivity)]
      have hpr : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      nlinarith [mul_lt_mul_of_pos_left hpr Real.pi_pos]
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht'⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
    have htan := Real.le_tan ht.le ht'
    rw [Real.tan_eq_sin_div_cos] at htan
    have htc := (le_div_iff₀ hc).1 htan
    rw [h]
    calc
      Real.cos t / Real.sin t ≤ 1 / t := (div_le_div_iff₀ hs ht).2 (by linarith)
      _ = _ := by simp only [t, one_div_div]
  have hw (y : ℕ) (hy : y ∈ Ico 1 p) :
      (p : ℝ) * (|Real.sin (Real.pi * B * y / p)| / |Real.sin (Real.pi * y / p)|) =
        ∑ z ∈ (univ : Finset (ZMod p)).erase 0, (-chordCoeff z) *
          ((1 - (ZMod.stdAddChar ((y : ZMod p) * ((B : ZMod p) * z))).re) /
            Real.sin (Real.pi * y / p)) := by
    have hs := sin_pos_fraction (mem_Ico.mp hy).1 (mem_Ico.mp hy).2
    rw [abs_of_pos hs, ← mul_div_assoc, mul_assoc Real.pi, ← Nat.cast_mul,
      ← chord_nat, chord_expansion, sum_div]
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
    simp only [zero_mul, AddChar.map_zero_eq_one, Complex.one_re, sub_self, mul_zero,
      zero_div, add_zero]
    apply sum_congr rfl
    intro z _
    rw [mul_div_assoc]
    simp only [Nat.cast_mul, mul_comm, mul_assoc]
  have hk0 : 0 ≤ K := (sub_self (A 0)).symm.trans_le (cosecantCos_gap hp 0)
  calc
    _ = (∑ z ∈ (univ : Finset (ZMod p)).erase 0, (-chordCoeff z) * (A 0 - A (B * z))) / p := by
      apply (eq_div_iff hp'.ne').2
      rw [mul_comm _ (p : ℝ), mul_sum]
      rw [sum_congr rfl hw, sum_comm]
      simp only [A, cosecantCos, mul_zero, AddChar.map_zero_eq_one, Complex.one_re,
        ← sum_sub_distrib, ← sub_div, mul_sum]
    _ ≤ (∑ z ∈ (univ : Finset (ZMod p)).erase 0, (-chordCoeff z) * K) / p := by
      apply div_le_div_of_nonneg_right _ hp'.le
      exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (cosecantCos_gap hp (B * z))
        (neg_nonneg.mpr (chordCoeff_nonpos (by omega) (mem_erase.mp hz).1))
    _ = chordCoeff (0 : ZMod p) * K / p := by rw [← sum_mul, hCoeffSum]
    _ ≤ (2 * p / Real.pi) * K / p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeffZero hk0) hp'.le
    _ = (2 / Real.pi) * K * p / p := by ring
    _ = _ := mul_div_cancel_right₀ _ hp'.ne'

private lemma first_cot_bound {t : ℝ} (ht : 0 < t) (ht' : t < Real.pi / 2) :
    2 * t * (Real.cos t / Real.sin t) + Real.log (t / Real.sin t) ≤ 2 := by
  let F (x : ℝ) := 3 * Real.sin x - x * (1 + 2 * Real.cos x)
  have hd (x : ℝ) : HasDerivAt F (Real.cos x - 1 + 2 * x * Real.sin x) x := by
    convert ((Real.hasDerivAt_sin x).const_mul 3).sub
      ((hasDerivAt_id x).mul (((Real.hasDerivAt_cos x).const_mul 2).const_add 1)) using 1
    · funext t
      simp [F, id, Pi.mul_apply, Pi.sub_apply]
    · simp [id]
      ring
  have hmono : MonotoneOn F (Set.Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    obtain ⟨hx₀, hxt⟩ := interior_subset hx
    have h₁ := Real.sin_le (show 0 ≤ x / 2 by positivity)
    have h₂ := Real.sin_le_sin_of_le_of_le_pi_div_two
      (x := x / 2) (y := x) (by linarith [Real.pi_pos]) (hxt.trans ht'.le) (by linarith)
    have h₃ := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ x / 2)
      (by linarith [Real.pi_pos] : x / 2 ≤ Real.pi)
    have hcos := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hcos
    nlinarith [Real.sin_sq_add_cos_sq (x / 2), mul_le_mul h₁ h₂ h₃ (show 0 ≤ x / 2 by positivity)]
  have hF := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
  simp only [F, Real.sin_zero, mul_zero, zero_mul, sub_zero] at hF
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  refine (add_le_add_right (Real.log_le_sub_one_of_pos (div_pos ht hs)) _).trans ?_
  rw [← mul_div_assoc, ← add_sub_assoc, ← add_div, sub_le_iff_le_add, div_le_iff₀ hs]
  nlinarith

private lemma cot_midpoint_le {a t : ℝ} (ha : 0 < a) (hat : a < t)
    (ht : t + a ≤ Real.pi / 2) :
    2 * a * (Real.cos t / Real.sin t) ≤
      Real.log (Real.sin (t + a)) - Real.log (Real.sin (t - a)) := by
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < t by linarith) (by linarith)
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩ (x := t)
  have hca := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩ (x := a)
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsub := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hat) (by linarith)
  have hadd := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t + a) (by linarith)
  let u := (Real.cos t / Real.sin t) * (Real.sin a / Real.cos a)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hminus : 1 - u = Real.sin (t - a) / (Real.sin t * Real.cos a) := by
    dsimp [u]
    rw [Real.sin_sub]
    field_simp
  have hplus : 1 + u = Real.sin (t + a) / (Real.sin t * Real.cos a) := by
    dsimp [u]
    rw [Real.sin_add]
    field_simp
  have hum : u < 1 := sub_pos.mp (hminus ▸ div_pos hsub (mul_pos hs hca))
  have htan := Real.le_tan ha.le (by linarith : a < Real.pi / 2)
  rw [Real.tan_eq_sin_div_cos] at htan
  have hu_le : a * (Real.cos t / Real.sin t) ≤ u := by
    dsimp [u]
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left htan (div_nonneg hc hs.le)
  have hlog := Real.sum_range_le_log_div hu hum 1
  simp only [sum_range_one] at hlog
  rw [hplus, hminus, div_div_div_cancel_right₀ (mul_pos hs hca).ne',
    Real.log_div hadd.ne' hsub.ne'] at hlog
  linarith

private lemma cot_sum_bound {p m : ℕ} (hp : p = 2 * m + 1) (hm : 1 ≤ m) :
    (Real.pi / p) * (∑ j ∈ range m, Real.cos (Real.pi * (2 * j + 1) / (2 * p)) /
        Real.sin (Real.pi * (2 * j + 1) / (2 * p))) ≤
      Real.log p + (2 - Real.log Real.pi) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpr : (p : ℝ) = 2 * m + 1 := by exact_mod_cast hp
  let a : ℝ := Real.pi / (2 * p)
  have ha : 0 < a := by dsimp [a]; positivity
  have hap : a < Real.pi / 2 := by
    dsimp [a]; rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left (show (1 : ℝ) < p by exact_mod_cast (show 1 < p by omega))
      Real.pi_pos]
  have hsum (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      ∑ j ∈ range k, 2 * a * (Real.cos ((2 * j + 1) * a) / Real.sin ((2 * j + 1) * a)) ≤
        2 * a * (Real.cos a / Real.sin a) +
          (Real.log (Real.sin (2 * k * a)) - Real.log (Real.sin (2 * a))) := by
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk₀ : k = 0
        · subst k
          simp
        · rw [sum_range_succ]
          have hr : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hkm
          have ho : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk₀
          have hstep := cot_midpoint_le (a := a) (t := (2 * k + 1) * a) ha
            (by nlinarith [mul_le_mul_of_nonneg_right ho ha.le])
            (by
              have hpa : (p : ℝ) * a = Real.pi / 2 := by dsimp [a]; field_simp
              rw [← hpa]
              push_cast at hr
              nlinarith [mul_le_mul_of_nonneg_right hr ha.le])
          rw [show (2 * (k : ℝ) + 1) * a + a = 2 * (↑(k + 1) : ℝ) * a by push_cast; ring,
            show (2 * (k : ℝ) + 1) * a - a = 2 * k * a by ring] at hstep
          linarith [ih (by omega) (by omega)]
  have h := hsum m hm le_rfl
  have hangle : 2 * (m : ℝ) * a = Real.pi / 2 - a := by dsimp [a]; field_simp; linarith
  rw [hangle, Real.sin_pi_div_two_sub, Real.sin_two_mul] at h
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hap⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  rw [Real.log_mul (mul_pos two_pos hs).ne' hc.ne'] at h
  have hf := first_cot_bound ha hap
  rw [Real.log_div ha.ne' hs.ne'] at hf
  have hlog : Real.log (2 * a) = Real.log Real.pi - Real.log p := by
    rw [show 2 * a = Real.pi / p by dsimp [a]; ring, Real.log_div Real.pi_ne_zero hp'.ne']
  rw [Real.log_mul two_ne_zero ha.ne'] at hlog
  rw [Real.log_mul two_ne_zero hs.ne'] at h
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range m, 2 * a * (Real.cos ((2 * j + 1) * a) /
        Real.sin ((2 * j + 1) * a)) := by
      apply sum_congr rfl
      intro j _
      dsimp [a]
      rw [show Real.pi * (2 * (j : ℝ) + 1) / (2 * p) =
        (2 * (j : ℝ) + 1) * (Real.pi / (2 * p)) by ring]
      ring
    _ ≤ _ := by linarith

private lemma explicit_cosine_constant :
    (4 / Real.pi ^ 2) * (2 - Real.log Real.pi) ≤ (0.35 : ℝ) := by
  have hπ := Real.pi_gt_d2
  have hlog : (1.14 : ℝ) < Real.log Real.pi := by
    have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 0.14 / 3 by norm_num)
    have he : Real.log (1 + 0.14 / 3) = Real.log (3.14 : ℝ) - Real.log 3 := by
      rw [show (1 + 0.14 / 3 : ℝ) = 3.14 / 3 by norm_num,
        Real.log_div (by norm_num) (by norm_num)]
    rw [he] at h
    norm_num at h
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9,
      Real.log_le_log (by norm_num : (0 : ℝ) < 3.14) hπ.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
  nlinarith [sq_nonneg (Real.pi - 3.14)]

private lemma norm_sum_unit_le (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) (N : ℕ) :
    ‖∑ j ∈ range N, g j‖ ≤ N :=
  (norm_sum_le _ _).trans (by simp [hg])

private lemma translated_interval_sub_le (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) (B t : ℕ) :
    ‖(∑ j ∈ range B, g j) - ∑ j ∈ range B, g (t + j)‖ ≤ 2 * (t : ℝ) := by
  have he : (∑ j ∈ range B, g j) + (∑ j ∈ range t, g (B + j)) =
      (∑ j ∈ range t, g j) + ∑ j ∈ range B, g (t + j) := by
    rw [← sum_range_add, ← sum_range_add, add_comm B t]
  rw [show (∑ j ∈ range B, g j) - (∑ j ∈ range B, g (t + j)) =
    (∑ j ∈ range t, g j) - ∑ j ∈ range t, g (B + j) by linear_combination he]
  have h := norm_sum_unit_le (fun j => g (B + j)) (fun j => hg _) t
  exact (norm_sub_le _ _).trans (by linarith [norm_sum_unit_le g hg t])

private lemma sum_range_double_cast (H : ℕ) :
    (∑ t ∈ range H, 2 * (t : ℝ)) = H * ((H : ℝ) - 1) := by
  induction H with
  | zero => simp
  | succ H ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private lemma smoothed_completion {p : ℕ} [NeZero p] (g : ZMod p → ℂ)
    (hg : ∀ x, ‖g x‖ = 1) {M : ℝ} (hM : ∀ y, ‖ZMod.dft g y‖ ≤ M)
    (B H : ℕ) (hH : 0 < H) :
    ‖∑ j ∈ range B, g ((j : ZMod p) + 1)‖ ≤ (H : ℝ) - 1 +
      ((∑ y ∈ range p, ‖intervalWeight B (y : ZMod p)‖ *
        (‖intervalWeight H (y : ZMod p)‖ / H)) / p) * M := by
  let S (t : ℕ) := ∑ j ∈ range B, g ((j : ZMod p) + 1 + (t : ZMod p))
  let T := ∑ t ∈ range H, S t
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hpr : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hdiff : ‖S 0 - T / H‖ ≤ (H : ℝ) - 1 := by
    rw [← mul_div_cancel_left₀ (S 0) (show (H : ℂ) ≠ 0 by exact_mod_cast hH.ne'),
      ← sub_div, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hHr).2
    change ‖(H : ℂ) * S 0 - (∑ t ∈ range H, S t)‖ ≤ ((H : ℝ) - 1) * H
    rw [mul_comm ((H : ℝ) - 1), ← sum_range_double_cast,
      show (H : ℂ) * S 0 = ∑ _ ∈ range H, S 0 by simp [nsmul_eq_mul], ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
    have hS₀ : S 0 = ∑ j ∈ range B, g ((j : ZMod p) + 1) := by simp [S]
    have hSₜ : S t = ∑ j ∈ range B, g (((t + j : ℕ) : ZMod p) + 1) := by
      apply sum_congr rfl
      intro j _
      push_cast
      congr 1
      ring
    rw [hS₀, hSₜ]
    exact translated_interval_sub_le (fun j => g ((j : ZMod p) + 1)) (fun j => hg _) B t
  have hFourier (x : ZMod p) :
      (p : ℂ) * g x = ∑ y : ZMod p, ZMod.stdAddChar (y * x) * ZMod.dft g y := by
    calc
      _ = ZMod.dft (ZMod.dft g) (-x) := by
        simpa only [neg_neg, smul_eq_mul] using (congrFun (ZMod.dft_dft g) (-x)).symm
      _ = _ := by rw [ZMod.dft_apply]; simp only [mul_neg, neg_neg, smul_eq_mul]
  have hshift (t j : ℕ) (y : ZMod p) :
      ZMod.stdAddChar (y * ((j : ZMod p) + 1 + (t : ZMod p))) =
        (ZMod.stdAddChar ((t : ZMod p) * y) * ZMod.stdAddChar ((j : ZMod p) * y)) *
          ZMod.stdAddChar y := by
    rw [mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, mul_one,
      mul_comm y (j : ZMod p), mul_comm y (t : ZMod p)]
    ring
  have hT : (p : ℂ) * T =
      ∑ y : ZMod p, intervalWeight H y * intervalWeight B y *
        ZMod.stdAddChar y * ZMod.dft g y := by
    dsimp only [T, S]
    simp_rw [mul_sum, hFourier, hshift]
    simp_rw [sum_comm (s := range B) (t := univ)]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    change _ = (∑ t ∈ range H, ZMod.stdAddChar ((t : ZMod p) * y)) *
      (∑ j ∈ range B, ZMod.stdAddChar ((j : ZMod p) * y)) *
        ZMod.stdAddChar y * ZMod.dft g y
    simp_rw [sum_mul, mul_sum, sum_mul]
  let U : ℝ := ∑ y ∈ range p, ‖intervalWeight H (y : ZMod p)‖ * ‖intervalWeight B (y : ZMod p)‖
  have hTnorm : ‖T / (H : ℂ)‖ ≤
        ((∑ y ∈ range p, ‖intervalWeight B (y : ZMod p)‖ *
          (‖intervalWeight H (y : ZMod p)‖ / H)) / p) * M := by
    have h := (norm_sum_le univ (fun y : ZMod p => intervalWeight H y * intervalWeight B y *
      ZMod.stdAddChar y * ZMod.dft g y)).trans
      (sum_le_sum (g := fun y : ZMod p => ‖intervalWeight H y‖ * ‖intervalWeight B y‖ * M)
        (fun y _ => by
          simp only [norm_mul, AddChar.norm_apply, mul_one]
          exact mul_le_mul_of_nonneg_left (hM y) (by positivity)))
    rw [← hT, norm_mul, Complex.norm_natCast, ← sum_mul, sum_zmod] at h
    have h' : ‖T‖ ≤ U * M / p := (le_div_iff₀ hpr).2 (by simpa only [U, mul_comm ‖T‖] using h)
    have hU : (∑ y ∈ range p, ‖intervalWeight B (y : ZMod p)‖ *
        (‖intervalWeight H (y : ZMod p)‖ / H)) = U / H := by
      dsimp only [U]
      rw [sum_div]
      apply sum_congr rfl
      intro y _
      ring
    rw [norm_div, Complex.norm_natCast, hU]
    refine (div_le_div_of_nonneg_right h' hHr.le).trans_eq ?_
    ring
  calc
    _ = ‖(S 0 - T / (H : ℂ)) + T / (H : ℂ)‖ := by simp [S]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hdiff hTnorm)

private lemma cast_sub_eq_neg {p : ℕ} [NeZero p] {y : ℕ} (hy : y ≤ p) :
    ((p - y : ℕ) : ZMod p) = -(y : ZMod p) := by
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.sub_add_cancel hy)
  simpa only [Nat.cast_add, ZMod.natCast_self, eq_neg_iff_add_eq_zero] using h

private lemma intervalWeight_le_half {p y : ℕ} [NeZero p] (N : ℕ) (hy : 1 ≤ y)
    (hyp : 2 * y < p) :
    ‖intervalWeight N (y : ZMod p)‖ ≤ (p : ℝ) / (2 * y) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hyp' : 2 * (y : ℝ) < p := by exact_mod_cast hyp
  have hs := sin_pos_fraction hy (show y < p by omega)
  have hl := Real.mul_le_sin
    (x := Real.pi * y / (p : ℝ)) (by positivity)
    (by
      rw [div_le_iff₀ hp']
      nlinarith [mul_le_mul_of_nonneg_left hyp'.le Real.pi_pos.le])
  have he : (2 / Real.pi) * (Real.pi * y / (p : ℝ)) = 2 * y / p := by
    field_simp [Real.pi_ne_zero]
  rw [he] at hl
  rw [intervalWeight_norm N y hy (by omega), abs_of_pos hs]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hs.le).trans
    (by
      simpa only [one_div_div] using one_div_le_one_div_of_le (by positivity) hl)

private lemma sum_inv_sq_le {K m : ℕ} (hK : 0 < K) (hKm : K ≤ m) :
    (∑ y ∈ Icc (K + 1) m, (1 : ℝ) / (y : ℝ) ^ 2) ≤ 1 / K - 1 / m := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases hKm.eq_or_lt with he | he
      · subst K
        simp [Icc_eq_empty_of_lt]
      · have hKm' : K ≤ m := by omega
        have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        rw [sum_Icc_succ_top (by omega)]
        have hstep : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / m - 1 / ((m : ℝ) + 1) := by
          have h : (1 : ℝ) / (m + 1) ≤ 1 / (m : ℝ) :=
            one_div_le_one_div_of_le hm (by linarith)
          calc
            _ = (1 / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) := by
              rw [one_div, ← inv_pow, pow_two, one_div]
            _ ≤ (1 / (m : ℝ)) * (1 / ((m : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right h (by positivity)
            _ = _ := by field_simp; ring
        push_cast
        linarith [ih hKm']

private lemma smoothed_weights_bound {p m : ℕ} [NeZero p] (hp : p = 2 * m + 1)
    (hp9 : 9 ≤ p) (B : ℕ) (hB : 1 ≤ B) :
    let K := p.sqrt
    let H := K + 1
    (∑ y ∈ range p, ‖intervalWeight B (y : ZMod p)‖ *
        (‖intervalWeight H (y : ZMod p)‖ / H)) / p ≤
      2 / Real.pi ^ 2 * Real.log p + 2.2 + (B : ℝ) / p := by
  intro K H
  have h₃ : 3 ≤ K := Nat.le_sqrt'.2 (by norm_num; exact hp9)
  have hKsq : (K : ℝ) ^ 2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  have hpr : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpH : (p : ℝ) < (H : ℝ) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' p
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast h₃
  have hHr : (H : ℝ) = (K : ℝ) + 1 := Nat.cast_succ K
  have hK3 : 3 * (K : ℝ) ≤ p := by nlinarith
  have hK3n : 3 * K ≤ p := by exact_mod_cast hK3
  have hKm : K ≤ m := by omega
  have hKp : K < p := by omega
  let P (y : ℕ) := ‖intervalWeight B (y : ZMod p)‖ *
      (‖intervalWeight H (y : ZMod p)‖ / H)
  have hsym : (∑ y ∈ range p, P y) = B + 2 * ∑ y ∈ Icc 1 m, P y := by
    rw [sum_range_eq_add_Ico _ (by omega : 0 < p), sum_symmetric hp]
    · simp [P, intervalWeight, nsmul_eq_mul]
    · intro y hy
      have hy' : y ≤ p := (mem_Icc.mp hy).2.trans (by omega)
      simp only [P, cast_sub_eq_neg hy', intervalWeight_norm_neg]
  have hsplit : (∑ y ∈ Icc 1 m, P y) =
      (∑ y ∈ Icc 1 K, P y) + ∑ y ∈ Icc (K + 1) m, P y := by
    simp_rw [← Ico_add_one_right_eq_Icc]
    exact (sum_Ico_consecutive P (by omega) (by omega)).symm
  have hlow : (∑ y ∈ Icc 1 K, P y) ≤
      ∑ y ∈ Icc 1 K, |Real.sin (Real.pi * B * y / p)| / |Real.sin (Real.pi * y / p)| := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hy₀, hyK⟩ := mem_Icc.mp hy
    dsimp [P]
    rw [← mul_one (|Real.sin _| / |Real.sin _|), ← intervalWeight_norm B y hy₀ (hyK.trans_lt hKp)]
    gcongr
    exact (div_le_one (by positivity : (0 : ℝ) < H)).2 (intervalWeight_norm_le H _)
  have htail : (∑ y ∈ Icc (K + 1) m, P y) ≤ (p : ℝ) ^ 2 / (4 * H) * (1 / K) := by
    calc
      _ ≤ ∑ y ∈ Icc (K + 1) m, (p : ℝ) ^ 2 / (4 * H) * (1 / (y : ℝ) ^ 2) := by
        apply sum_le_sum
        intro y hy
        obtain ⟨hy₀, hy₁⟩ := mem_Icc.mp hy
        calc
          _ ≤ ((p : ℝ) / (2 * y)) * (((p : ℝ) / (2 * y)) / H) :=
            mul_le_mul (intervalWeight_le_half B (by omega) (by omega))
              (div_le_div_of_nonneg_right (intervalWeight_le_half H (by omega) (by omega))
                (Nat.cast_nonneg _)) (by positivity) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((sum_inv_sq_le (by omega : 0 < K) hKm).trans (by simp))
          (by positivity)
  have hweighted := sum_abs_sin_div_abs_sin_lt p K B (by omega) hKp
  have hlog : Real.log K ≤ Real.log p / 2 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (K : ℝ)^2) hKsq
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hconst : 4 / Real.pi ^ 2 * (Real.eulerMascheroniConstant + Real.log 2) ≤ 0.7 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith [Real.eulerMascheroniConstant_lt_two_thirds, Real.log_two_lt_d9,
      Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  have hgap : (2 / Real.pi) * ((K : ℝ) / ((p : ℝ) - K)) ≤ 0.4 := by
    have h : (K : ℝ) / ((p : ℝ) - K) ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    calc
      _ ≤ (2 / Real.pi) * (1 / 2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by
        rw [show (2 / Real.pi) * (1 / 2) = 1 / Real.pi by ring, div_le_iff₀ Real.pi_pos]
        linarith [Real.pi_gt_three]
  have herr : 10 / (Real.pi ^ 2 * (K : ℝ)) ≤ 0.4 := by
    rw [div_le_iff₀ (by positivity)]
    have hπ : (9 : ℝ) ≤ Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
    nlinarith [mul_le_mul hπ hKr (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg Real.pi)]
  have htail' : (p : ℝ) / (2 * H * K) ≤ 0.7 := by
    rw [div_le_iff₀ (by positivity)]
    rw [hHr] at hpH ⊢
    nlinarith [sq_nonneg ((K : ℝ) - 3)]
  have hlog' : 4 / Real.pi ^ 2 * Real.log K ≤ 2 / Real.pi ^ 2 * Real.log p := by
    calc
      _ ≤ 4 / Real.pi ^ 2 * (Real.log p / 2) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  rw [hsym, hsplit]
  calc
    _ ≤ ((B : ℝ) + 2 * ((2 / Real.pi ^ 2 * p * Real.log K +
        2 * p / Real.pi ^ 2 * (Real.eulerMascheroniConstant + Real.log 2) +
        p / Real.pi * (K / ((p : ℝ) - K)) + 5 * p / (Real.pi ^ 2 * K)) +
        (p : ℝ) ^ 2 / (4 * H) * (1 / K))) / p := by
      gcongr
      exact hlow.trans hweighted.le
    _ = (B : ℝ) / p + (4 / Real.pi ^ 2 * Real.log K +
        4 / Real.pi ^ 2 * (Real.eulerMascheroniConstant + Real.log 2) +
        (2 / Real.pi) * ((K : ℝ) / ((p : ℝ) - K)) + 10 / (Real.pi ^ 2 * K) +
        (p : ℝ) / (2 * H * K)) := by
      field_simp [Real.pi_ne_zero, hpr.ne', show (H : ℝ) ≠ 0 by linarith,
        show (K : ℝ) ≠ 0 by linarith, show (p : ℝ) - K ≠ 0 by linarith]
      ring
    _ ≤ _ := by linarith

private lemma interval_weights_bound {p : ℕ} [NeZero p] (hp : p.Prime) (B : ℕ) :
    (∑ y ∈ range p, ‖intervalWeight B (y : ZMod p)‖) / p ≤
      4 / Real.pi ^ 2 * Real.log p + (B : ℝ) / p + 0.35 := by
  have hzero : intervalWeight B (0 : ZMod p) = B := by
    simp [intervalWeight, nsmul_eq_mul]
  rw [sum_range_eq_add_Ico _ hp.pos, Nat.cast_zero, hzero, Complex.norm_natCast, add_div]
  suffices (∑ y ∈ Ico 1 p, ‖intervalWeight B (y : ZMod p)‖) / p ≤
    4 / Real.pi ^ 2 * Real.log p + 0.35 by linarith
  by_cases h₂ : p = 2
  · subst p
    have hi : Ico (1 : ℕ) 2 = {1} := by decide
    rw [hi, sum_singleton, intervalWeight_norm B 1 (by decide) (by decide)]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one, Real.sin_pi_div_two, abs_one, div_one]
    have hπ : Real.pi ^ 2 ≤ 16 := by
      nlinarith [Real.pi_lt_four, Real.pi_pos, mul_nonneg
        (show 0 ≤ 4 - Real.pi by linarith [Real.pi_lt_four])
        (show 0 ≤ 4 + Real.pi by positivity)]
    have h : (0.15 : ℝ) ≤ 4 / Real.pi ^ 2 * Real.log 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
      linarith [Real.log_two_gt_d9]
    linarith [Real.abs_sin_le_one (Real.pi * (B : ℝ) / 2)]
  · obtain ⟨m, hm⟩ := hp.odd_of_ne_two h₂
    have hm₁ : 1 ≤ m := by have := hp.one_lt; omega
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hr : (∑ y ∈ Ico 1 p, ‖intervalWeight B (y : ZMod p)‖) =
        ∑ y ∈ Ico 1 p, |Real.sin (Real.pi * B * y / p)| / |Real.sin (Real.pi * y / p)| :=
      sum_congr rfl fun y hy => intervalWeight_norm B y (mem_Ico.mp hy).1 (mem_Ico.mp hy).2
    rw [hr]
    calc
      _ ≤ ((2 / Real.pi) *
          (2 * ∑ j ∈ range m, Real.cos (Real.pi * (2 * j + 1) / (2 * p)) /
            Real.sin (Real.pi * (2 * j + 1) / (2 * p)))) / p :=
        div_le_div_of_nonneg_right (chord_weighted_sum hm hm₁ B) hp'.le
      _ = (4 / Real.pi ^ 2) * ((Real.pi / p) *
          (∑ j ∈ range m, Real.cos (Real.pi * (2 * j + 1) / (2 * p)) /
            Real.sin (Real.pi * (2 * j + 1) / (2 * p)))) := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ (4 / Real.pi ^ 2) * (Real.log p + (2 - Real.log Real.pi)) :=
        mul_le_mul_of_nonneg_left (cot_sum_bound hm hm₁) (by positivity)
      _ ≤ _ := by rw [mul_add]; exact add_le_add_right explicit_cosine_constant _

/-- The additive character of the reduction of the polynomial. -/
private noncomputable def polynomialPhase {p : ℕ} [NeZero p] (f : Polynomial ℤ) (x : ZMod p) : ℂ :=
  ZMod.stdAddChar (f.eval₂ (Int.castRingHom (ZMod p)) x)

private lemma phase_nat {p : ℕ} [NeZero p] (f : Polynomial ℤ) (x : ℕ) :
    exp (2 * Real.pi * I * ((f.eval (x : ℤ) : ℤ) : ℂ) / p) =
      polynomialPhase f (x : ZMod p) := by
  have h := Polynomial.eval₂_at_apply (p := f) (Int.castRingHom (ZMod p)) (x : ℤ)
  change f.eval₂ (Int.castRingHom (ZMod p)) (((x : ℤ) : ZMod p)) =
    ((f.eval (x : ℤ) : ℤ) : ZMod p) at h
  have hchar := congrArg (ZMod.stdAddChar (N := p)) h
  simpa only [polynomialPhase, Int.cast_natCast, ZMod.stdAddChar_coe]
    using hchar.symm

private lemma complete_coefficient {p : ℕ} [NeZero p] (f : Polynomial ℤ) (y : ZMod p) :
    ZMod.dft (polynomialPhase f) (-y) =
      ∑ x ∈ Icc 1 p, exp (2 * Real.pi * I * ((f.eval (x : ℤ) + y.val * x : ℤ) : ℂ) / p) := by
  rw [ZMod.dft_apply, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod p)), sum_zmod,
    ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro x _
  rw [← ZMod.stdAddChar_coe (N := p), Int.cast_add, AddChar.map_add_eq_mul]
  have h_eval := Polynomial.eval₂_at_apply (p := f) (Int.castRingHom (ZMod p)) ((x : ℤ) + 1)
  change f.eval₂ (Int.castRingHom (ZMod p)) (((x : ℤ) + 1 : ℤ) : ZMod p) =
    ((f.eval ((x : ℤ) + 1) : ℤ) : ZMod p) at h_eval
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at h_eval
  simp [polynomialPhase, h_eval, mul_comm, add_comm]

end ExplicitCompletion

open ExplicitCompletion

@[expose] public section

/-- **Explicit completion bound for incomplete exponential sums.** Let $p$ be a prime, write
$e_p(t) = e^{2\pi i t/p}$, let $f$ be a polynomial with integer coefficients whose reduction
modulo $p$ has degree at least $2$, and let $B$ be an integer with $1 \le B \le p$. Put
$\Phi(f, p) = \max_{0 \le y \le p-1} \left|\sum_{x=1}^{p} e_p(f(x) + yx)\right|$. Then
$\left|\sum_{x=1}^{B} e_p(f(x))\right| \le
\min\left\{\frac{2}{\pi^2} \log p + 3.29 + \frac{B}{p},
\frac{4}{\pi^2} \log p + \frac{B}{p} + 0.35\right\} \Phi(f, p)$.

Source: Todd Cochrane, *Explicit Estimates for Incomplete Exponential Sums*, INTEGERS 25
(2025), Article A48, Theorem 1.1 (`integers-2025-A48-thm-1-1`). -/
public theorem norm_incompleteSum_le_min_mul_sup (p : ℕ) (hp : p.Prime)
    (f : Polynomial ℤ) (hf : 2 ≤ (f.map (Int.castRingHom (ZMod p))).natDegree) (B : ℕ)
    (hB₁ : 1 ≤ B) (hB₂ : B ≤ p) :
    ‖∑ x ∈ Icc 1 B, exp (2 * Real.pi * I * ((f.eval (x : ℤ) : ℤ) : ℂ) / p)‖ ≤
      min (2 / Real.pi ^ 2 * Real.log p + 3.29 + B / p)
          (4 / Real.pi ^ 2 * Real.log p + B / p + 0.35) *
        (((range p).sup fun y : ℕ =>
          ‖∑ x ∈ Icc 1 p,
            exp (2 * Real.pi * I * ((f.eval (x : ℤ) + y * x : ℤ) : ℂ) / p)‖₊ : NNReal) : ℝ)
    := by
  -- Fourier completion applies to polynomial phases of every degree.
  have _ := hf
  let : NeZero p := ⟨hp.ne_zero⟩
  let g : ZMod p → ℂ := polynomialPhase f
  let S (y : ℕ) : ℂ :=
    ∑ x ∈ Icc 1 p, exp (2 * Real.pi * I * ((f.eval (x : ℤ) + y * x : ℤ) : ℂ) / p)
  let M : ℝ := ((range p).sup fun y => ‖S y‖₊ : NNReal)
  have hM : Real.sqrt p ≤ M := sqrt_le_sup_norm_completeSum p hp f
  have hM₀ : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hDFT (y : ZMod p) : ‖ZMod.dft g y‖ ≤ M := by
    have h := complete_coefficient (p := p) f (-y)
    rw [neg_neg] at h
    rw [h]
    exact NNReal.coe_le_coe.mpr (le_sup (f := fun j => ‖S j‖₊) (mem_range.mpr (-y).val_lt))
  have hg (x : ZMod p) : ‖g x‖ = 1 := by simp only [g, polynomialPhase, AddChar.norm_apply]
  change _ ≤ min _ _ * M
  simp_rw [phase_nat (p := p) f]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ZMod p)]
  change ‖∑ j ∈ range B, g ((j : ZMod p) + 1)‖ ≤ min _ _ * M
  rw [min_mul_of_nonneg _ _ hM₀, le_min_iff]
  constructor
  · by_cases hlarge : 9 ≤ p
    · obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
      let K := p.sqrt
      have hK : (K : ℝ) ≤ Real.sqrt p :=
        (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2 (by exact_mod_cast Nat.sqrt_le' p)
      have hs := smoothed_completion g hg hDFT B (K + 1) (by omega)
      have hw := smoothed_weights_bound hm hlarge B hB₁
      have hmul := mul_le_mul_of_nonneg_right hw hM₀
      dsimp only [K] at hs hK
      push_cast at hs hmul
      have hsep := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 3.29 - 2.2 by norm_num) hM₀
      linarith only [hs, hmul, hK.trans hM, hsep]
    · have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp9 : (p : ℝ) ≤ 9 := by exact_mod_cast (show p ≤ 9 by omega)
      have hB : (B : ℝ) ≤ p := by exact_mod_cast hB₂
      have hroot : Real.sqrt p ≤ 3 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, hp9.trans (by norm_num)⟩
      have hlen : (p : ℝ) ≤ 3 * Real.sqrt p := by
        nlinarith [Real.sq_sqrt hp'.le, Real.sqrt_nonneg (p : ℝ),
          mul_nonneg (Real.sqrt_nonneg (p : ℝ)) (sub_nonneg.mpr hroot)]
      have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have hconst : (3 : ℝ) ≤ 2 / Real.pi ^ 2 * Real.log p + 3.29 + (B : ℝ) / p := by
        linarith [mul_nonneg (show 0 ≤ 2 / Real.pi ^ 2 by positivity) hlog,
          show (0 : ℝ) ≤ (B : ℝ) / p by positivity]
      exact (norm_sum_unit_le (fun j => g ((j : ZMod p) + 1)) (fun j => hg _) B).trans
        (hB.trans (hlen.trans ((mul_le_mul_of_nonneg_left hM (by norm_num)).trans
          (mul_le_mul_of_nonneg_right hconst hM₀))))
  · have hs := smoothed_completion g hg hDFT B 1 Nat.one_pos
    have hW (y : ZMod p) : intervalWeight 1 y = 1 := by simp [intervalWeight]
    simp only [hW, norm_one, Nat.cast_one, div_one, mul_one, sub_self, zero_add] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (interval_weights_bound hp B) hM₀)

end

end MetaMathlibExt
