/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.NumberTheory.ContinuedFractions.CommonPrefix

import MathlibExt.NumberTheory.LagrangeUnimodularInvariance
import MathlibExt.NumberTheory.NLagrangeSecondHurwitz
import MathlibExt.NumberTheory.QuadraticSurdQuotients
import MathlibExt.NumberTheory.RealQuadraticPrimeNorms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Congruence conditions for five Markoff points

`MetaMathlibExt.markoff_points_mem_nLagrangeSpectrum_iff` characterizes the first five Markoff
values in the prime-index Lagrange spectrum. Continued-fraction bounds identify the possible
periodic tails. A matrix fixing a tail gives a quadratic norm of absolute value equal to the
prime, and reduction of binary quadratic forms gives the congruence conditions.
-/

namespace MetaMathlibExt

open Filter Topology

private theorem prime_approximability {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : Irrational x) :
    nLagrangeApproximability p x =
      max (nLagrangeApproximability 1 x) (nLagrangeApproximability 1 ((p : ℝ) * x)) := by
  have step := (nApproximability_eq_sup_divisors p hp.one_lt.le x (x + 1) hx
    (by simpa using hx.add_intCast 1) (by simp)).1
  simpa [hp.divisors] using step

private noncomputable abbrev Mobius (a b c d : ℤ) (x : ℝ) : ℝ :=
  (a * x + b) / (c * x + d)

private def InOrbit (x y : ℝ) : Prop :=
  ∃ a b c d : ℤ, |a * d - b * c| = 1 ∧ x = Mobius a b c d y

private theorem orbit_approximability {x y : ℝ} (hy : Irrational y) (hxy : InOrbit x y) :
    nLagrangeApproximability 1 x = nLagrangeApproximability 1 y := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := hxy
  exact lagrange_value_unimodular hy a b c d hdet

private theorem linear_ne_zero {y : ℝ} (hy : Irrational y) {c d : ℤ}
    (h : c ≠ 0 ∨ d ≠ 0) : (c : ℝ) * y + d ≠ 0 := by
  intro hz
  by_cases hc : c = 0
  · subst c
    exact (h.resolve_left (not_not_intro rfl)) (by simpa using hz)
  · apply hy.ne_rat ((-d : ℚ) / c)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hc : (c : ℝ) ≠ 0)).mpr
    linarith only [hz]

private theorem orbit_irrational {x y : ℝ} (hy : Irrational y) (hxy : InOrbit x y) :
    Irrational x := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := hxy
  have hc : (c : ℝ) * y + d ≠ 0 :=
    linear_ne_zero hy (by by_contra! hh; simp [hh.1, hh.2] at hdet)
  intro hyRat
  obtain ⟨r, hr⟩ := hyRat
  have hr' := (eq_div_iff hc).mp hr
  have hcoef : (r : ℝ) * c - a ≠ 0 := by
    intro hz
    have hconst : (r : ℝ) * d - b = 0 := by linear_combination hr' - y * hz
    have hzero : (a : ℝ) * d - b * c = 0 := by linear_combination c * hconst - d * hz
    norm_cast at hzero
    simp [hzero] at hdet
  apply hy.ne_rat ((b - (r : ℚ) * d) / (r * c - a))
  push_cast
  apply (eq_div_iff hcoef).mpr
  linear_combination hr'

-- Compose the two integral changes of coordinates with the dilation by the prime.
private theorem scaled_orbits_comp {p : ℕ} (hp : p.Prime) {x y z : ℝ}
    (hy : Irrational y) (hz : Irrational z)
    (h : InOrbit x y) (h' : InOrbit ((p : ℝ) * x) z) :
    ∃ a b c d : ℤ, |a * d - b * c| = p ∧ Mobius a b c d y = z := by
  obtain ⟨a, b, c, d, hA, hxy⟩ := h
  obtain ⟨e, f, g, j, hB, hpxy⟩ := h'
  let P : ℤ := p
  let A := j * P * a - f * c
  let B := j * P * b - f * d
  let C := e * c - g * P * a
  let D := e * d - g * P * b
  have hdet : |A * D - B * C| = p := by
    have he : A * D - B * C = (a * d - b * c) * (e * j - f * g) * P := by
      dsimp [A, B, C, D]
      ring
    rw [he, abs_mul, abs_mul, hA, hB, one_mul, one_mul, abs_of_nonneg (Int.natCast_nonneg p)]
  have hden : (C : ℝ) * y + D ≠ 0 := linear_ne_zero hy (by
    by_contra! hh
    simp [hh.1, hh.2] at hdet
    exact hp.ne_zero (by exact_mod_cast hdet.symm))
  refine ⟨A, B, C, D, hdet, (div_eq_iff hden).mpr ?_⟩
  have hcd : (c : ℝ) * y + d ≠ 0 := linear_ne_zero hy (by
    by_contra! h
    simp [h.1, h.2] at hA)
  have hgj : (g : ℝ) * z + j ≠ 0 := linear_ne_zero hz (by
    by_contra! h
    simp [h.1, h.2] at hB)
  have ex := (eq_div_iff hcd).mp hxy
  have ep := (eq_div_iff hgj).mp hpxy
  dsimp [A, B, C, D, P]
  push_cast
  linear_combination ((j : ℝ) + g * z) * (p : ℝ) * (-ex) + (c * y + d) * ep

-- For the converse, row operations factor a determinant-p matrix through the dilation.
private theorem scaled_orbits_of_fixed {p : ℕ} (hp : p.Prime) {y : ℝ} (hy : Irrational y)
    {a b c d : ℤ} (hdet : |a * d - b * c| = p) (hfix : Mobius a b c d y = y) :
    ∃ x : ℝ, InOrbit x y ∧ InOrbit ((p : ℝ) * x) y := by
  have hden : (c : ℝ) * y + d ≠ 0 := linear_ne_zero hy (by
    by_contra! hh
    simp [hh.1, hh.2] at hdet
    exact hp.ne_zero (by exact_mod_cast hdet.symm))
  have hn : (a : ℝ) * y + b = y * (c * y + d) := (div_eq_iff hden).mp hfix
  let P : ℤ := p
  have hP : 0 < P := Int.natCast_pos.mpr hp.pos
  have hPr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases hz : P ∣ c ∧ P ∣ d
  · obtain ⟨⟨C, hc⟩, ⟨D, hd⟩⟩ := hz
    have hdet' : |c * b - d * a| = p := by
      rw [← abs_neg, show -(c * b - d * a) = a * d - b * c by ring, hdet]
    rw [hc, hd, show P * C * b - P * D * a = P * (C * b - D * a) by ring,
      abs_mul, abs_of_pos hP] at hdet'
    have hd₁ : |C * b - D * a| = 1 := mul_left_cancel₀ hP.ne' (hdet'.trans (mul_one P).symm)
    have hab : (a : ℝ) * y + b ≠ 0 := by
      rw [hn]
      exact mul_ne_zero (by simpa using hy.ne_rat 0) hden
    have hscale : (p : ℝ) * Mobius C D a b y = Mobius 0 1 1 0 y := by
      dsimp [Mobius]
      simp only [Int.cast_zero, Int.cast_one, zero_mul, zero_add, one_mul, add_zero]
      have hy₀ : y ≠ 0 := by simpa using hy.ne_rat 0
      rw [← mul_div_assoc, div_eq_div_iff hab hy₀, hn, hc, hd]
      dsimp [P]
      push_cast
      ring
    exact ⟨_, ⟨C, D, a, b, hd₁, rfl⟩, ⟨0, 1, 1, 0, by norm_num, hscale⟩⟩
  · let : Fact p.Prime := ⟨hp⟩
    have hzero : (a : ZMod p) * d - b * c = 0 := by
      rcases abs_eq_abs.mp (hdet.trans (abs_of_pos hP).symm) with h | h
      · simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (a * d - b * c) p).mpr
          (h.symm ▸ (dvd_refl P))
      · have hv : P ∣ a * d - b * c := h.symm ▸ dvd_neg.mpr (dvd_refl P)
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (a * d - b * c) p).mpr hv
    have shift : ∃ r : ℤ, P ∣ a + r * c ∧ P ∣ b + r * d := by
      have hex : ∃ r : ZMod p, (a : ZMod p) + r * c = 0 ∧ (b : ZMod p) + r * d = 0 := by
        by_cases hc : (c : ZMod p) = 0
        · have hd : (d : ZMod p) ≠ 0 := by
            intro hd
            exact hz ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc,
              (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd⟩
          refine ⟨-(b : ZMod p) / d, ?_, ?_⟩
          · simp only [hc, mul_zero, sub_zero, mul_eq_zero, add_zero] at hzero ⊢
            exact hzero.resolve_right hd
          · field_simp
            ring
        · refine ⟨-(a : ZMod p) / c, ?_, ?_⟩
          · field_simp
            ring
          · field_simp
            linear_combination -hzero
      obtain ⟨r, hr₁, hr₂⟩ := hex
      refine ⟨r.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
      · simpa [ZMod.natCast_zmod_val] using hr₁
      · simpa [ZMod.natCast_zmod_val] using hr₂
    obtain ⟨r, ⟨A, hA⟩, ⟨B, hB⟩⟩ := shift
    have hd₁ : |A * d - B * c| = 1 := by
      have hf : P * (A * d - B * c) = a * d - b * c := by
        linear_combination -d * hA + c * hB
      rw [← hf, abs_mul, abs_of_pos hP] at hdet
      exact mul_left_cancel₀ hP.ne' (hdet.trans (mul_one P).symm)
    refine ⟨Mobius A B c d y, ⟨A, B, c, d, hd₁, rfl⟩, 1, r, 0, 1, by simp, ?_⟩
    simp only [Mobius, Int.cast_one, Int.cast_zero, zero_mul, zero_add, div_one, one_mul]
    rw [← mul_div_assoc, div_eq_iff hden]
    have hAr : (a : ℝ) + r * c = p * A := by exact_mod_cast hA
    have hBr : (b : ℝ) + r * d = p * B := by exact_mod_cast hB
    linear_combination hn - y * hAr - hBr

private theorem mobius_preserves_quadratic_field {x y : ℝ} (hx : Irrational x)
    {m n r s a b c A B C : ℤ} (hdet : m * s - n * r ≠ 0) (hy : y = Mobius m n r s x)
    (ha : a ≠ 0) (h₁ : (a : ℝ) * x ^ 2 + b * x + c = 0)
    (h₂ : (A : ℝ) * y ^ 2 + B * y + C = 0) :
    ∃ u v : ℤ, v ≠ 0 ∧ u ^ 2 * (b ^ 2 - 4 * a * c) = v ^ 2 * (B ^ 2 - 4 * A * C) := by
  have hd : (r : ℝ) * x + s ≠ 0 := linear_ne_zero hx (by
    by_contra! h
    simp [h.1, h.2] at hdet)
  let U := A * m ^ 2 + B * m * r + C * r ^ 2
  let V := 2 * A * m * n + B * (m * s + n * r) + 2 * C * r * s
  let W := A * n ^ 2 + B * n * s + C * s ^ 2
  have hU : (U : ℝ) * x ^ 2 + V * x + W = 0 := by
    have hmap := (eq_div_iff hd).mp hy
    dsimp [U, V, W]
    push_cast
    linear_combination ((r : ℝ) * x + s) ^ 2 * h₂ -
      ((A : ℝ) * (y * (r * x + s) + (m * x + n)) + B * (r * x + s)) * hmap
  have hlin : ((a * V - U * b : ℤ) : ℝ) * x + (a * W - U * c : ℤ) = 0 := by
    push_cast
    linear_combination (a : ℝ) * hU - (U : ℝ) * h₁
  have hz : a * V - U * b = 0 ∧ a * W - U * c = 0 := by
    by_cases h : a * V - U * b = 0
    · exact ⟨h, by_contra fun hn => linear_ne_zero hx (.inr hn) hlin⟩
    · exact False.elim (linear_ne_zero hx (.inl h) hlin)
  refine ⟨U, a * (m * s - n * r), mul_ne_zero ha hdet, ?_⟩
  have hdisc : V ^ 2 - 4 * U * W = (m * s - n * r) ^ 2 * (B ^ 2 - 4 * A * C) := by
    dsimp [U, V, W]
    ring
  calc
    _ = (a * V) ^ 2 - 4 * (a * U) * (a * W) := by
      rw [sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2]
      ring
    _ = a ^ 2 * (V ^ 2 - 4 * U * W) := by ring
    _ = _ := by rw [hdisc]; ring

private theorem nonsquare_discriminant_product {d D u v : ℤ}
    (hD : 0 < D) (hd : 0 < d) (hn : ¬ IsSquare (d * D))
    (hv : v ≠ 0) (he : u ^ 2 * d = v ^ 2 * D) : False := by
  have hpos : (0 : ℝ) ≤ (d * D : ℤ) := by exact_mod_cast (mul_pos hd hD).le
  have he' : (u : ℝ) ^ 2 * d = (v : ℝ) ^ 2 * D := by exact_mod_cast he
  have hs : (((u : ℚ) * d / v : ℚ) : ℝ) ^ 2 = (d * D : ℤ) := by
    push_cast
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    field_simp
    exact he'
  have hs' := Real.sq_sqrt hpos
  have hr := (irrational_sqrt_intCast_iff_of_nonneg (mul_pos hd hD).le).mpr hn
  have heq : Real.sqrt (↑(d * D) : ℝ) = ((u : ℚ) * d / v : ℚ) ∨
      Real.sqrt (↑(d * D) : ℝ) = (-(u : ℚ) * d / v : ℚ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs'.trans hs.symm) with h | h
    · exact .inl h
    · right
      push_cast at h ⊢
      linear_combination h
  exact heq.elim (hr.ne_rat _) (hr.ne_rat _)

private noncomputable abbrev stepCF (x : ℝ) := (Int.fract x)⁻¹
private noncomputable abbrev tailCF (x : ℝ) (n : ℕ) := stepCF^[n] x
private noncomputable abbrev digitCF (x : ℝ) (n : ℕ) := ⌊tailCF x n⌋

private theorem tailCF_next (x : ℝ) (n : ℕ) :
    tailCF x (n + 1) = stepCF (tailCF x n) := Function.iterate_succ_apply' ..

private theorem tailCF_add (x : ℝ) (i j : ℕ) :
    tailCF x (i + j) = tailCF (tailCF x j) i := Function.iterate_add_apply ..

private theorem irr_stepCF {x : ℝ} (hx : Irrational x) : Irrational (stepCF x) := by
  exact (by simpa only [Int.fract] using hx.sub_intCast ⌊x⌋ : Irrational (Int.fract x)).inv

private theorem irr_tailCF {x : ℝ} (hx : Irrational x) (n : ℕ) : Irrational (tailCF x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [tailCF_next]; exact irr_stepCF ih

private theorem tailCF_gt_one {x : ℝ} (hx : Irrational x) (n : ℕ) : 1 < tailCF x (n + 1) := by
  rw [tailCF_next]
  have hpos : 0 < Int.fract (tailCF x n) :=
    lt_of_le_of_ne (Int.fract_nonneg _) (by
      intro hz
      exact (irr_tailCF hx n).ne_int ⌊tailCF x n⌋ (sub_eq_zero.mp hz.symm))
  exact (one_lt_inv₀ hpos).mpr (Int.fract_lt_one _)

private theorem orbit_of_tailCF {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
    (n : ℕ) (h : InOrbit (tailCF x n) y) : InOrbit x y := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    change InOrbit (tailCF (stepCF x) n) y at h
    obtain ⟨a, b, c, d, hdet, heq⟩ := ih (irr_stepCF hx) h
    let k := ⌊x⌋
    have hnum : (a : ℝ) * y + b ≠ 0 := linear_ne_zero hy (by
      by_contra! hzero
      simp [hzero.1, hzero.2] at hdet)
    have ha : x = (k : ℝ) + (stepCF x)⁻¹ := by
      rw [stepCF, inv_inv, Int.floor_add_fract]
    refine ⟨k * a + c, k * b + d, a, b, ?_, ?_⟩
    · rw [show (k * a + c) * b - (k * b + d) * a = -(a * d - b * c) by ring, abs_neg]
      exact hdet
    · rw [ha, heq]
      simp only [Mobius, inv_div, Int.cast_add, Int.cast_mul]
      apply (eq_div_iff hnum).mpr
      rw [add_mul, div_mul_cancel₀ _ hnum]
      ring

private theorem tailCF_rec (x : ℝ) (n : ℕ) :
    tailCF x n = (digitCF x n : ℝ) + (tailCF x (n + 1))⁻¹ := by
  rw [tailCF_next, stepCF, inv_inv]
  exact (Int.floor_add_fract _).symm

private theorem unique_bounded_tail {x y : ℝ}
    (he : ∀ i, digitCF x i = digitCF y i)
    (hxy : ∀ i, 1 ≤ digitCF x i ∧ digitCF x i ≤ 2) : x = y := by
  have bounds {z : ℝ} (hz : ∀ i, 1 ≤ digitCF z i ∧ digitCF z i ≤ 2) (i : ℕ) :
      (4 / 3 : ℝ) ≤ tailCF z i ∧ tailCF z i ≤ 3 := by
    have hlow (j : ℕ) : 1 ≤ tailCF z j := by
      have := Int.floor_le (tailCF z j)
      have hh : (1 : ℝ) ≤ digitCF z j := by exact_mod_cast (hz j).1
      exact hh.trans this
    have hhigh (j : ℕ) : tailCF z j ≤ 3 := by
      have := Int.lt_floor_add_one (tailCF z j)
      have hh : (digitCF z j : ℝ) ≤ 2 := by exact_mod_cast (hz j).2
      linarith only [this, hh]
    refine ⟨?_, hhigh i⟩
    have hinv := one_div_le_one_div_of_le (zero_lt_one.trans_le (hlow (i + 1))) (hhigh (i + 1))
    have hh : (1 : ℝ) ≤ digitCF z i := by exact_mod_cast (hz i).1
    linarith only [tailCF_rec z i, hh, hinv, one_div (tailCF z (i + 1))]
  have hx := bounds hxy
  have hy := bounds (fun i => he i ▸ hxy i)
  have hdec (i : ℕ) : |tailCF x i - tailCF y i| ≤ (3 / 4 : ℝ) *
      |tailCF x (i + 1) - tailCF y (i + 1)| := by
    set u := tailCF x (i + 1)
    set v := tailCF y (i + 1)
    have hu : 0 < u := (by norm_num : (0 : ℝ) < 4 / 3).trans_le (hx (i + 1)).1
    have hv : 0 < v := (by norm_num : (0 : ℝ) < 4 / 3).trans_le (hy (i + 1)).1
    have hh : tailCF x i - tailCF y i = u⁻¹ - v⁻¹ := by
      have he' : (digitCF x i : ℝ) = digitCF y i := by exact_mod_cast he i
      linear_combination tailCF_rec x i - tailCF_rec y i + he'
    rw [hh, ← one_div, ← one_div, div_sub_div _ _ hu.ne' hv.ne',
      one_mul, mul_one, abs_div, abs_sub_comm, abs_of_pos (mul_pos hu hv)]
    apply (div_le_iff₀ (mul_pos hu hv)).mpr
    have hprod : (1 : ℝ) ≤ (3 / 4) * (u * v) := by
      have hm := mul_le_mul (hx (i + 1)).1 (hy (i + 1)).1 (by norm_num) hu.le
      linarith
    calc
      _ = 1 * |u - v| := (one_mul _).symm
      _ ≤ ((3 / 4) * (u * v)) * |u - v| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ = _ := by ring
  have hpow (k : ℕ) : |x - y| ≤ (3 / 4 : ℝ) ^ k * |tailCF x k - tailCF y k| := by
    induction k with
    | zero => simp [tailCF]
    | succ k ih =>
      rw [pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (hdec k) (by positivity))
  have hle (k : ℕ) : |x - y| ≤ (3 / 4 : ℝ) ^ k * 3 := by
    refine (hpow k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact abs_le.mpr ⟨by linarith [(hx k).1, (hy k).2], by linarith [(hx k).2, (hy k).1]⟩
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ))
    (by norm_num)).mul_const 3
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hle
  rw [zero_mul] at hz
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

private noncomputable def pastCF (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / ((digitCF x (n + 1) : ℝ) + pastCF x n)

private theorem digitCF_pos {x : ℝ} (hx : Irrational x) (n : ℕ) :
    1 ≤ digitCF x (n + 1) :=
  Int.le_floor.mpr (by simpa using (tailCF_gt_one hx n).le)

private theorem pastCF_bounds {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0 ≤ pastCF x n ∧ pastCF x n ≤ 1 := by
  induction n with
  | zero => simp [pastCF]
  | succ n ih =>
    have h : (1 : ℝ) ≤ (digitCF x (n + 1) : ℝ) := by exact_mod_cast digitCF_pos hx n
    have hsum : 1 ≤ (digitCF x (n + 1) : ℝ) + pastCF x n := le_add_of_le_of_nonneg h ih.1
    exact ⟨by rw [pastCF]; positivity, (div_le_one (zero_lt_one.trans_le hsum)).mpr hsum⟩

private theorem limsup_cut {x : ℝ} (hx : Irrational x) :
    nLagrangeApproximability 1 x =
      limsup (fun n : ℕ => ((tailCF x (n + 1) + pastCF x n : ℝ) : EReal)) atTop := by
  have hpast (n : ℕ) :
      (((List.range n).reverse.map (fun i => digitCF x (i + 1))).map ((↑) : ℤ → ℝ)).foldr
        (fun (b acc : ℝ) => 1 / (b + acc)) 0 = pastCF x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.map_cons, List.foldr_cons, ih, pastCF]
  have H := (convergent_quality_and_lagrange_limsup x hx).2
  dsimp only at H
  rw [H]
  rw [← limsup_nat_add _ 1]
  apply limsup_congr
  refine .of_forall fun n => congrArg Real.toEReal ?_
  rw [Nat.add_sub_cancel]
  simp only [bind_pure_comp, List.map_eq_map]
  rw [add_right_comm, Int.floor_add_fract]
  exact congrArg (fun t => tailCF x (n + 1) + t) (hpast n)

private noncomputable abbrev digitNat (x : ℝ) (n : ℕ) : ℕ := (digitCF x n).toNat

private noncomputable def word (x : ℝ) (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => digitNat x n :: word x (n + 1) k

private theorem word_length (x : ℝ) (n k : ℕ) : (word x n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [word, ih]

private theorem word_append (x : ℝ) (n i j : ℕ) :
    word x n (i + j) = word x n i ++ word x (n + i) j := by
  induction i generalizing n with
  | zero => simp [word]
  | succ i ih =>
    rw [Nat.succ_add, word, word, ih]
    simp only [List.cons_append, show n + 1 + i = n + (i + 1) by omega]

private def cfBounds : List ℕ → ℚ × ℚ
  | [] => (0, 1)
  | a :: w => (1 / ((a : ℚ) + (cfBounds w).2), 1 / ((a : ℚ) + (cfBounds w).1))

private theorem cfBounds_pos (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) :
    0 ≤ (cfBounds w).1 ∧ 0 ≤ (cfBounds w).2 := by
  induction w with
  | nil => norm_num [cfBounds]
  | cons a w ih =>
    have ha : (0 : ℚ) < a := by exact_mod_cast hw a (by simp)
    obtain ⟨h₁, h₂⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    simp only [cfBounds]
    constructor <;> positivity

private theorem cfBounds_cons {a : ℕ} (ha : 1 ≤ a) {w : List ℕ}
    (hw : ∀ b ∈ w, 1 ≤ b) {z : ℝ} (h : ((cfBounds w).1 : ℝ) ≤ z ∧ z ≤ (cfBounds w).2) :
    ((cfBounds (a :: w)).1 : ℝ) ≤ 1 / ((a : ℝ) + z) ∧
      1 / ((a : ℝ) + z) ≤ (cfBounds (a :: w)).2 := by
  have h₁ : 0 ≤ ((cfBounds w).1 : ℝ) := by exact_mod_cast (cfBounds_pos w hw).1
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  simp only [cfBounds, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
  exact ⟨one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg ha' (h₁.trans h.1))
    (add_le_add_right h.2 _),
    one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg ha' h₁) (add_le_add_right h.1 _)⟩

private theorem word_pos {x : ℝ} (hx : Irrational x) (n k : ℕ) (hn : 1 ≤ n) :
    ∀ a ∈ word x n k, 1 ≤ a := by
  induction k generalizing n with
  | zero => simp [word]
  | succ k ih =>
    simp only [word, List.mem_cons]
    rintro a (rfl | ha)
    · have := digitCF_pos hx (n - 1)
      have hn' : n - 1 + 1 = n := by omega
      rw [hn'] at this
      dsimp [digitNat]
      omega
    · exact ih (n + 1) (by omega) a ha

private theorem forward_bounds {x : ℝ} (hx : Irrational x) (n k : ℕ) :
    let w := word x (n + 1) k
    ((cfBounds w).1 : ℝ) ≤ Int.fract (tailCF x n) ∧
      Int.fract (tailCF x n) ≤ (cfBounds w).2 := by
  induction k generalizing n with
  | zero =>
    simpa only [word, cfBounds, Rat.cast_zero, Rat.cast_one] using
      (show 0 ≤ Int.fract (tailCF x n) ∧ Int.fract (tailCF x n) ≤ 1 from
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  | succ k ih =>
    have hd := digitCF_pos hx n
    have hdn : (digitNat x (n + 1) : ℝ) = (digitCF x (n + 1) : ℤ) := by
      rw [digitNat, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have hdn' : 1 ≤ digitNat x (n + 1) := by dsimp [digitNat]; omega
    have H := cfBounds_cons hdn' (word_pos hx (n + 1 + 1) k (by omega)) (ih (n + 1))
    have he : (digitCF x (n + 1) : ℝ) + Int.fract (tailCF x (n + 1)) = tailCF x (n + 1) :=
      Int.floor_add_fract _
    rw [hdn, he, one_div] at H
    have hr : (tailCF x (n + 1))⁻¹ = Int.fract (tailCF x n) := by
      change ((stepCF^[n + 1]) x)⁻¹ = _
      rw [Function.iterate_succ_apply', stepCF, inv_inv]
    rw [hr] at H
    exact H

private theorem backward_bounds {x : ℝ} (hx : Irrational x) (n k : ℕ) :
    let w := (word x (n + 1) k).reverse
    ((cfBounds w).1 : ℝ) ≤ pastCF x (n + k) ∧ pastCF x (n + k) ≤ (cfBounds w).2 := by
  induction k with
  | zero => simpa [word, cfBounds] using pastCF_bounds hx n
  | succ k ih =>
    rw [show k + 1 = k + (1 : ℕ) by rfl, word_append, List.reverse_append]
    have hshift : n + 1 + k = n + k + 1 := by omega
    rw [hshift]
    have hp := digitCF_pos hx (n + k)
    have hd : 1 ≤ digitNat x (n + k + 1) := by dsimp [digitNat]; omega
    have hdn : (digitNat x (n + k + 1) : ℝ) = (digitCF x (n + k + 1) : ℤ) := by
      rw [digitNat, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have HH := cfBounds_cons hd (fun a ha => word_pos hx (n + 1) k (by omega) a
      (List.mem_reverse.mp ha)) ih
    rw [hdn] at HH
    change _ ≤ pastCF x (n + (k + 1)) ∧ pastCF x (n + (k + 1)) ≤ _
    rw [show n + (k + 1) = n + k + 1 by omega, pastCF]
    simpa only [word, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      using HH

-- The cutoff lies strictly between the fifth and sixth classical Markoff values.
private def admissibleWindow (w : List ℕ) : Bool :=
  if w.length % 2 = 0 then true
  else
    let m := w.length / 2
    decide ((w[m]! : ℚ) + (cfBounds (w.take m).reverse).1 + (cfBounds (w.drop (m + 1))).1
      < 29993 / 10000)

private def extendWords (n : ℕ) (prev : List (List ℕ)) : List (List ℕ) :=
  ([1, 2].flatMap (fun a => prev.map (List.cons a))).filter
    fun w => prev.contains (w.take n) && admissibleWindow w

private def allowedWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => extendWords n (allowedWords n)

private theorem word_take (x : ℝ) (n i j : ℕ) (h : i ≤ j) :
    (word x n j).take i = word x n i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [word_append]
  nth_rw 1 [← word_length x n i]
  simp

private theorem word_drop (x : ℝ) (n i j : ℕ) (h : i ≤ j) :
    (word x n j).drop i = word x (n + i) (j - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [word_append, Nat.add_sub_cancel_left]
  nth_rw 1 [← word_length x n i]
  simp

private theorem word_getElem (x : ℝ) (n m k : ℕ) (h : m < k) :
    (word x n k)[m]! = digitNat x (n + m) := by
  induction m generalizing n k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [word]
  | succ m ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [word, List.getElem!_cons_succ, ih (n + 1) k (by omega)]
    rw [show n + 1 + m = n + (m + 1) by omega]

private theorem window_of_cut {x : ℝ} (hx : Irrational x) (n k : ℕ)
    (hd : ∀ j ≥ n, tailCF x (j + 1) + pastCF x j < (29993 / 10000 : ℝ)) :
    admissibleWindow (word x (n + 1) k) = true := by
  unfold admissibleWindow
  rw [word_length]
  split
  · rfl
  · rename_i hk
    let m := k / 2
    have hm : m < k := by dsimp [m]; omega
    have hm₁ : m + 1 ≤ k := by omega
    have hk' : k - (m + 1) = m := by dsimp [m]; omega
    change decide ((_ : ℚ) + _ + _ < 29993 / 10000) = true
    apply decide_eq_true
    rw [word_getElem x _ m k hm, word_take _ _ m k hm.le, word_drop _ _ (m + 1) k hm₁, hk']
    have hshift : n + 1 + (m + 1) = n + m + 1 + 1 := by omega
    rw [hshift]
    have hB := (backward_bounds hx n m).1
    have hF := (forward_bounds hx (n + m + 1) m).1
    have hD := digitCF_pos hx (n + m)
    have hcast : (digitNat x (n + 1 + m) : ℝ) = (digitCF x (n + m + 1) : ℤ) := by
      rw [show n + 1 + m = n + m + 1 by omega, digitNat, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega)]
    have hcut := hd (n + m) (by omega)
    have hReal :
        (digitNat x (n + 1 + m) : ℝ) + ((cfBounds (word x (n + 1) m).reverse).1 : ℝ) +
          ((cfBounds (word x (n + m + 1 + 1) m)).1 : ℝ) < 29993 / 10000 := by
      rw [hcast]
      linarith only [hB, hF, hcut, Int.floor_add_fract (tailCF x (n + m + 1))]
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hReal

private theorem word_allowed {x : ℝ} (hx : Irrational x) (n k : ℕ)
    (hd : ∀ j ≥ n, digitCF x (j + 1) ≤ 2)
    (hc : ∀ j ≥ n, tailCF x (j + 1) + pastCF x j < (29993 / 10000 : ℝ)) :
    word x (n + 1) k ∈ allowedWords k := by
  induction k generalizing n with
  | zero => simp [word, allowedWords]
  | succ k ih =>
    have hu := ih n hd hc
    have hv := ih (n + 1) (fun j hj => hd j (by omega)) (fun j hj => hc j (by omega))
    have hw := window_of_cut hx n (k + 1) hc
    rw [allowedWords, extendWords, List.mem_filter]
    refine ⟨?_, Bool.and_eq_true_iff.mpr ⟨?_, hw⟩⟩
    · simp only [word, List.mem_flatMap, List.mem_map]
      have hl := digitCF_pos hx n
      have hh := hd n le_rfl
      have hm : digitNat x (n + 1) ∈ [1, 2] := by
        simp [digitNat]
        omega
      exact ⟨digitNat x (n + 1), hm, word x (n + 1 + 1) k, hv, rfl⟩
    · rw [word_take _ _ k (k + 1) (Nat.le_succ _), List.contains_iff_mem]
      exact hu

private abbrev Phase := Fin 18

private def phaseNext (i : Phase) : Phase :=
  if i.val < 2 then i
  else if i.val = 5 then 2
  else if i.val = 11 then 6
  else if i.val = 17 then 12
  else Fin.ofNat _ (i.val + 1)

private def phaseDigit (i : Phase) : ℕ :=
  [1, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2][i.val]!

private def phaseWord (i : Phase) : ℕ → List ℕ
  | 0 => []
  | n + 1 => phaseDigit i :: phaseWord (phaseNext i) n

-- For each length-sixteen vertex in enumeration order, the number of reachable vertices.
private def vertexRank (w : List ℕ) : ℕ :=
  let ranks : List (ℕ × ℕ) :=
    [(0, 11), (1, 10), (3, 9), (6, 7), (7, 1), (12, 6),
   (24, 4), (25, 1), (48, 3), (96, 1), (97, 1), (771, 10),
   (780, 15), (1536, 45), (1537, 10), (1539, 9), (1542, 8), (1543, 1),
   (1560, 13), (1561, 3), (3072, 36), (3073, 10), (3075, 9), (3078, 7),
   (3079, 1), (3084, 7), (3096, 2), (3097, 1), (3120, 12), (3123, 2),
   (3267, 1), (3276, 17), (3278, 1), (3279, 4), (6144, 28), (6145, 10),
   (6147, 9), (6150, 7), (6151, 1), (6156, 6), (6168, 5), (6169, 1),
   (6192, 1), (6240, 2), (6241, 12), (6246, 1), (6552, 4), (6553, 15),
   (6558, 2), (6559, 1), (12288, 22), (12289, 10), (12291, 9), (12294, 7),
   (12295, 1), (12300, 6), (12312, 4), (12313, 1), (12336, 4), (12480, 1),
   (12483, 12), (13104, 3), (13107, 14), (13116, 1), (15564, 22), (15566, 1),
   (15567, 4), (15603, 9), (16371, 1), (16377, 2), (16380, 3), (16382, 4),
   (16383, 8), (24576, 17), (24577, 10), (24579, 9), (24582, 7), (24583, 1),
   (24588, 6), (24600, 4), (24601, 1), (24624, 3), (24672, 2), (24673, 1),
   (24966, 12), (24967, 1), (26136, 16), (26137, 3), (26209, 2), (26214, 14),
   (26215, 6), (26526, 10), (26527, 1), (29488, 3), (29491, 17), (29500, 1),
   (29646, 1), (29647, 10), (31128, 4), (31129, 18), (31134, 2), (31135, 1),
   (31206, 1), (31207, 9), (32755, 1), (32761, 2), (32764, 3), (32766, 4),
   (32767, 6), (32768, 12), (32769, 10), (32771, 9), (32774, 7), (32775, 1),
   (32780, 6), (32792, 4), (32793, 1), (32816, 3), (32864, 1), (32865, 1),
   (33153, 1), (34304, 45), (34305, 10), (34307, 9), (34310, 8), (34311, 1),
   (34328, 12), (34329, 3), (34401, 2), (34406, 18), (34407, 6), (38912, 28),
   (38913, 10), (38915, 9), (38918, 7), (38919, 1), (38924, 6), (38936, 5),
   (38937, 1), (38960, 1), (39008, 2), (39009, 13), (39014, 1), (39320, 4),
   (39321, 14), (39326, 2), (39327, 1), (40569, 9), (40947, 1), (40953, 2),
   (40956, 3), (40958, 4), (40959, 11), (49152, 14), (49153, 10), (49155, 9),
   (49158, 7), (49159, 1), (49164, 6), (49176, 4), (49177, 1), (49200, 3),
   (49248, 1), (49249, 1), (49344, 1), (49932, 12), (49968, 3), (49971, 24),
   (52272, 15), (52275, 2), (52419, 1), (52428, 14), (52430, 1), (52431, 4),
   (53052, 9), (53235, 1), (53241, 2), (53244, 3), (53246, 4), (53247, 15),
   (57344, 17), (57345, 10), (57347, 9), (57350, 7), (57351, 1), (57356, 6),
   (57368, 4), (57369, 1), (57392, 3), (57440, 2), (57441, 1), (57734, 13),
   (57735, 1), (58977, 2), (58982, 15), (58983, 6), (59294, 9), (59295, 1),
   (62256, 3), (62259, 17), (62268, 1), (62414, 1), (62415, 9), (63896, 4),
   (63897, 18), (63902, 2), (63903, 1), (63974, 1), (63975, 10), (65523, 1),
   (65529, 2), (65532, 3), (65534, 4), (65535, 5)]
  let code := w.foldl (fun acc a => 2 * acc + (a - 1)) 0
  ((ranks.find? fun r => r.1 == code).map Prod.snd).getD 0

private theorem phase_word_injective {i j : Phase} (h : phaseWord i 16 = phaseWord j 16) :
    i = j := by
  have H : ∀ i j : Fin 18, phaseWord i 16 = phaseWord j 16 → i = j := by decide +kernel
  exact H i j h

-- A binary encoding of the admissible words at each length up to seventeen.
private def decodedWords (len : ℕ) (codes : List ℕ) : List (List ℕ) :=
  codes.map fun code => (List.range len).map fun j =>
    if code.testBit (len - 1 - j) then 2 else 1

private def wordCodes : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2, 3]
  | 3 => [0, 1, 3, 4, 5, 6, 7]
  | 4 => [0, 1, 3, 6, 7, 8, 9, 11, 12, 13, 14, 15]
  | 5 => [0, 1, 3, 6, 7, 12, 14, 15, 16, 17, 19, 24, 25,
    27, 28, 30, 31]
  | 6 => [0, 1, 3, 6, 7, 12, 14, 15, 24, 25, 28, 30, 31,
    32, 33, 35, 38, 39, 48, 49, 51, 56, 57, 60, 62, 63]
  | 7 => [0, 1, 3, 6, 7, 12, 24, 25, 28, 30, 31, 48, 49,
    51, 57, 60, 62, 63, 64, 65, 67, 70, 71, 76, 78, 79,
    96, 97, 99, 102, 103, 112, 113, 115, 121, 124, 126, 127]
  | 8 => [0, 1, 3, 6, 7, 12, 24, 25, 48, 49, 51, 57, 60,
    62, 63, 96, 97, 99, 102, 103, 115, 121, 124, 126, 127, 128,
    129, 131, 134, 135, 140, 152, 153, 156, 158, 159, 192, 193, 195,
    198, 199, 204, 206, 207, 224, 225, 227, 230, 231, 243, 249, 252,
    254, 255]
  | 9 => [0, 1, 3, 6, 7, 12, 24, 25, 48, 51, 96, 97, 99,
    102, 103, 121, 124, 126, 127, 192, 193, 195, 198, 199, 204, 206,
    207, 230, 231, 243, 249, 252, 254, 255, 256, 257, 259, 262, 263,
    268, 304, 307, 313, 316, 318, 319, 384, 385, 387, 390, 391, 396,
    408, 409, 414, 415, 448, 449, 451, 454, 455, 460, 462, 463, 486,
    487, 499, 505, 508, 510, 511]
  | 10 => [0, 1, 3, 6, 7, 12, 24, 25, 48, 51, 96, 97, 102,
    103, 192, 193, 195, 198, 199, 204, 206, 207, 243, 249, 252, 254,
    255, 384, 385, 387, 390, 391, 396, 408, 409, 414, 415, 460, 462,
    463, 486, 487, 499, 505, 508, 510, 511, 512, 513, 515, 518, 519,
    524, 536, 537, 608, 609, 614, 615, 633, 636, 638, 639, 768, 769,
    771, 774, 775, 780, 816, 819, 828, 830, 831, 896, 897, 899, 902,
    903, 908, 920, 921, 926, 927, 972, 974, 975, 998, 999, 1011, 1017,
    1020, 1022, 1023]
  | 11 => [0, 1, 3, 6, 7, 12, 24, 25, 48, 96, 97, 102, 103,
    192, 193, 195, 204, 206, 207, 384, 385, 387, 390, 391, 396, 408,
    409, 414, 415, 486, 487, 499, 505, 508, 510, 511, 768, 769, 771,
    774, 775, 780, 816, 819, 828, 920, 921, 926, 927, 972, 974, 975,
    1011, 1017, 1020, 1022, 1023, 1024, 1025, 1027, 1030, 1031, 1036, 1048, 1049,
    1072, 1075, 1216, 1217, 1219, 1228, 1230, 1231, 1267, 1273, 1276, 1278, 1279,
    1536, 1537, 1539, 1542, 1543, 1548, 1560, 1561, 1633, 1638, 1639, 1657, 1660,
    1662, 1663, 1792, 1793, 1795, 1798, 1799, 1804, 1840, 1843, 1852, 1944, 1945,
    1950, 1951, 1996, 1998, 1999, 2035, 2041, 2044, 2046, 2047]
  | 12 => [0, 1, 3, 6, 7, 12, 24, 25, 48, 96, 97, 192, 193,
    195, 204, 206, 207, 384, 385, 387, 390, 391, 408, 409, 414, 415,
    768, 769, 771, 774, 775, 780, 816, 819, 828, 972, 974, 975, 1011,
    1017, 1020, 1022, 1023, 1536, 1537, 1539, 1542, 1543, 1548, 1560, 1561, 1633,
    1638, 1639, 1657, 1840, 1843, 1852, 1944, 1945, 1950, 1951, 2035, 2041, 2044,
    2046, 2047, 2048, 2049, 2051, 2054, 2055, 2060, 2072, 2073, 2096, 2144, 2145,
    2150, 2151, 2432, 2433, 2435, 2438, 2439, 2456, 2457, 2462, 2463, 2534, 2535,
    2547, 2553, 2556, 2558, 2559, 3072, 3073, 3075, 3078, 3079, 3084, 3096, 3097,
    3120, 3123, 3267, 3276, 3278, 3279, 3315, 3321, 3324, 3326, 3327, 3584, 3585,
    3587, 3590, 3591, 3596, 3608, 3609, 3681, 3686, 3687, 3705, 3888, 3891, 3900,
    3992, 3993, 3998, 3999, 4083, 4089, 4092, 4094, 4095]
  | 13 => [0, 1, 3, 6, 7, 12, 24, 25, 48, 96, 97, 192, 195,
    384, 385, 387, 390, 391, 408, 409, 414, 415, 768, 769, 771, 774,
    775, 780, 816, 819, 828, 1536, 1537, 1539, 1542, 1543, 1548, 1560, 1561,
    1633, 1638, 1639, 1944, 1945, 1950, 1951, 2035, 2041, 2044, 2046, 2047, 3072,
    3073, 3075, 3078, 3079, 3084, 3096, 3097, 3120, 3123, 3267, 3276, 3278, 3279,
    3315, 3681, 3686, 3687, 3705, 3888, 3891, 3900, 4083, 4089, 4092, 4094, 4095,
    4096, 4097, 4099, 4102, 4103, 4108, 4120, 4121, 4144, 4288, 4291, 4300, 4302,
    4303, 4864, 4865, 4867, 4870, 4871, 4876, 4912, 4915, 4924, 5070, 5071, 5107,
    5113, 5116, 5118, 5119, 6144, 6145, 6147, 6150, 6151, 6156, 6168, 6169, 6192,
    6240, 6241, 6246, 6534, 6535, 6552, 6553, 6558, 6559, 6630, 6631, 6643, 6649,
    6652, 6654, 6655, 7168, 7169, 7171, 7174, 7175, 7180, 7192, 7193, 7216, 7219,
    7372, 7374, 7375, 7411, 7777, 7782, 7783, 7801, 7984, 7987, 7996, 8179, 8185,
    8188, 8190, 8191]
  | 14 => [0, 1, 3, 6, 7, 12, 24, 25, 48, 96, 97, 192, 195,
    384, 385, 390, 391, 768, 769, 771, 774, 775, 780, 816, 819, 828,
    1536, 1537, 1539, 1542, 1543, 1548, 1560, 1561, 1633, 1638, 1639, 3072, 3073,
    3075, 3078, 3079, 3084, 3096, 3097, 3120, 3123, 3267, 3276, 3278, 3279, 3888,
    3891, 3900, 4083, 4089, 4092, 4094, 4095, 6144, 6145, 6147, 6150, 6151, 6156,
    6168, 6169, 6192, 6240, 6241, 6246, 6534, 6535, 6552, 6553, 6558, 6559, 6630,
    6631, 7372, 7374, 7375, 7411, 7777, 7782, 7783, 7801, 8179, 8185, 8188, 8190,
    8191, 8192, 8193, 8195, 8198, 8199, 8204, 8216, 8217, 8240, 8288, 8289, 8576,
    8577, 8582, 8583, 8600, 8601, 8606, 8607, 9728, 9729, 9731, 9734, 9735, 9740,
    9752, 9753, 9825, 9830, 9831, 10142, 10143, 10227, 10233, 10236, 10238, 10239, 12288,
    12289, 12291, 12294, 12295, 12300, 12312, 12313, 12336, 12480, 12483, 12492, 13068, 13104,
    13107, 13116, 13262, 13263, 13299, 13305, 13308, 13310, 13311, 14336, 14337, 14339, 14342,
    14343, 14348, 14360, 14361, 14384, 14432, 14433, 14438, 14744, 14745, 14750, 14751, 14822,
    14823, 15564, 15566, 15567, 15603, 15969, 15974, 15975, 15993, 16371, 16377, 16380, 16382,
    16383]
  | 15 => [0, 1, 3, 6, 7, 12, 24, 25, 48, 96, 97, 385, 390,
    391, 768, 769, 771, 780, 1536, 1537, 1539, 1542, 1543, 1548, 1560, 1561,
    1633, 1638, 1639, 3072, 3073, 3075, 3078, 3079, 3084, 3096, 3097, 3120, 3123,
    3267, 3276, 3278, 3279, 6144, 6145, 6147, 6150, 6151, 6156, 6168, 6169, 6192,
    6240, 6241, 6246, 6552, 6553, 6558, 6559, 7777, 7782, 7783, 7801, 8179, 8185,
    8188, 8190, 8191, 12288, 12289, 12291, 12294, 12295, 12300, 12312, 12313, 12336, 12480,
    12483, 13068, 13104, 13107, 13116, 13262, 13263, 14744, 14745, 14750, 14751, 14822, 14823,
    15564, 15566, 15567, 15603, 16371, 16377, 16380, 16382, 16383, 16384, 16385, 16387, 16390,
    16391, 16396, 16408, 16409, 16432, 16480, 16481, 16576, 17152, 17153, 17155, 17164, 17200,
    17203, 17212, 19456, 19457, 19459, 19462, 19463, 19468, 19480, 19481, 19504, 19507, 19651,
    19660, 19662, 19663, 20284, 20467, 20473, 20476, 20478, 20479, 24576, 24577, 24579, 24582,
    24583, 24588, 24600, 24601, 24624, 24672, 24673, 24966, 24967, 24984, 24985, 26136, 26137,
    26209, 26214, 26215, 26526, 26527, 26611, 26617, 26620, 26622, 26623, 28672, 28673, 28675,
    28678, 28679, 28684, 28696, 28697, 28720, 28864, 28867, 29488, 29491, 29500, 29646, 29647,
    31128, 31129, 31134, 31135, 31206, 31207, 31948, 31950, 31951, 31987, 32755, 32761, 32764,
    32766, 32767]
  | 16 => [0, 1, 3, 6, 7, 12, 24, 25, 48, 96, 97, 771, 780,
    1536, 1537, 1539, 1542, 1543, 1560, 1561, 3072, 3073, 3075, 3078, 3079, 3084,
    3096, 3097, 3120, 3123, 3267, 3276, 3278, 3279, 6144, 6145, 6147, 6150, 6151,
    6156, 6168, 6169, 6192, 6240, 6241, 6246, 6552, 6553, 6558, 6559, 12288, 12289,
    12291, 12294, 12295, 12300, 12312, 12313, 12336, 12480, 12483, 13104, 13107, 13116, 15564,
    15566, 15567, 15603, 16371, 16377, 16380, 16382, 16383, 24576, 24577, 24579, 24582, 24583,
    24588, 24600, 24601, 24624, 24672, 24673, 24966, 24967, 26136, 26137, 26209, 26214, 26215,
    26526, 26527, 29488, 29491, 29500, 29646, 29647, 31128, 31129, 31134, 31135, 31206, 31207,
    32755, 32761, 32764, 32766, 32767, 32768, 32769, 32771, 32774, 32775, 32780, 32792, 32793,
    32816, 32864, 32865, 33153, 34304, 34305, 34307, 34310, 34311, 34328, 34329, 34401, 34406,
    34407, 38912, 38913, 38915, 38918, 38919, 38924, 38936, 38937, 38960, 39008, 39009, 39014,
    39320, 39321, 39326, 39327, 40569, 40947, 40953, 40956, 40958, 40959, 49152, 49153, 49155,
    49158, 49159, 49164, 49176, 49177, 49200, 49248, 49249, 49344, 49932, 49968, 49971, 52272,
    52275, 52419, 52428, 52430, 52431, 53052, 53235, 53241, 53244, 53246, 53247, 57344, 57345,
    57347, 57350, 57351, 57356, 57368, 57369, 57392, 57440, 57441, 57734, 57735, 58977, 58982,
    58983, 59294, 59295, 62256, 62259, 62268, 62414, 62415, 63896, 63897, 63902, 63903, 63974,
    63975, 65523, 65529, 65532, 65534, 65535]
  | 17 => [0, 1, 3, 6, 7, 12, 24, 25, 48, 96, 97, 1542, 1543,
    1560, 1561, 3072, 3073, 3075, 3078, 3079, 3084, 3120, 3123, 6144, 6145, 6147,
    6150, 6151, 6156, 6168, 6169, 6192, 6240, 6241, 6246, 6552, 6553, 6558, 6559,
    12288, 12289, 12291, 12294, 12295, 12300, 12312, 12313, 12336, 12480, 12483, 13104, 13107,
    13116, 24576, 24577, 24579, 24582, 24583, 24588, 24600, 24601, 24624, 24672, 24673, 24966,
    24967, 26209, 26214, 26215, 31128, 31129, 31134, 31135, 31206, 31207, 32755, 32761, 32764,
    32766, 32767, 49152, 49153, 49155, 49158, 49159, 49164, 49176, 49177, 49200, 49248, 49249,
    49344, 49932, 52272, 52275, 52419, 52428, 52430, 52431, 53052, 58977, 58982, 58983, 59294,
    59295, 62256, 62259, 62268, 62414, 62415, 65523, 65529, 65532, 65534, 65535, 65536, 65537,
    65539, 65542, 65543, 65548, 65560, 65561, 65584, 65632, 65633, 68608, 68609, 68611, 68614,
    68615, 68620, 68656, 68659, 68803, 68812, 68814, 68815, 77824, 77825, 77827, 77830, 77831,
    77836, 77848, 77849, 77872, 78016, 78019, 78640, 78643, 78652, 81139, 81907, 81913, 81916,
    81918, 81919, 98304, 98305, 98307, 98310, 98311, 98316, 98328, 98329, 98352, 98400, 98401,
    99864, 99865, 99937, 99942, 99943, 104544, 104545, 104550, 104856, 104857, 104862, 104863,
    106105,
    106483, 106489, 106492, 106494, 106495, 114688, 114689, 114691, 114694, 114695, 114700,
    114712, 114713,
    114736, 114784, 114785, 114880, 115468, 117955, 117964, 117966, 117967, 118588, 124513,
    124518, 124519,
    124830, 124831, 127792, 127795, 127804, 127950, 127951, 131059, 131065, 131068, 131070, 131071]
  | _ => []

section

-- Kernel reduction checks each layer of the finite word enumeration.
set_option maxRecDepth 32768

private theorem allowedWords_eq_0 : allowedWords 0 = decodedWords 0 (wordCodes 0) := by rfl

private theorem allowedWords_eq_1 : allowedWords 1 = decodedWords 1 (wordCodes 1) := by
  rw [allowedWords, allowedWords_eq_0]
  decide +kernel

private theorem allowedWords_eq_2 : allowedWords 2 = decodedWords 2 (wordCodes 2) := by
  rw [allowedWords, allowedWords_eq_1]
  decide +kernel

private theorem allowedWords_eq_3 : allowedWords 3 = decodedWords 3 (wordCodes 3) := by
  rw [allowedWords, allowedWords_eq_2]
  decide +kernel

private theorem allowedWords_eq_4 : allowedWords 4 = decodedWords 4 (wordCodes 4) := by
  rw [allowedWords, allowedWords_eq_3]
  decide +kernel

private theorem allowedWords_eq_5 : allowedWords 5 = decodedWords 5 (wordCodes 5) := by
  rw [allowedWords, allowedWords_eq_4]
  decide +kernel

private theorem allowedWords_eq_6 : allowedWords 6 = decodedWords 6 (wordCodes 6) := by
  rw [allowedWords, allowedWords_eq_5]
  decide +kernel

private theorem allowedWords_eq_7 : allowedWords 7 = decodedWords 7 (wordCodes 7) := by
  rw [allowedWords, allowedWords_eq_6]
  decide +kernel

private theorem allowedWords_eq_8 : allowedWords 8 = decodedWords 8 (wordCodes 8) := by
  rw [allowedWords, allowedWords_eq_7]
  decide +kernel

private theorem allowedWords_eq_9 : allowedWords 9 = decodedWords 9 (wordCodes 9) := by
  rw [allowedWords, allowedWords_eq_8]
  decide +kernel

private theorem allowedWords_eq_10 : allowedWords 10 = decodedWords 10 (wordCodes 10) := by
  rw [allowedWords, allowedWords_eq_9]
  decide +kernel

private theorem allowedWords_eq_11 : allowedWords 11 = decodedWords 11 (wordCodes 11) := by
  rw [allowedWords, allowedWords_eq_10]
  decide +kernel

private theorem allowedWords_eq_12 : allowedWords 12 = decodedWords 12 (wordCodes 12) := by
  rw [allowedWords, allowedWords_eq_11]
  decide +kernel

private theorem allowedWords_eq_13 : allowedWords 13 = decodedWords 13 (wordCodes 13) := by
  rw [allowedWords, allowedWords_eq_12]
  decide +kernel

private theorem allowedWords_eq_14 : allowedWords 14 = decodedWords 14 (wordCodes 14) := by
  rw [allowedWords, allowedWords_eq_13]
  decide +kernel

private theorem allowedWords_eq_15 : allowedWords 15 = decodedWords 15 (wordCodes 15) := by
  rw [allowedWords, allowedWords_eq_14]
  decide +kernel

private theorem allowedWords_eq_16 : allowedWords 16 = decodedWords 16 (wordCodes 16) := by
  rw [allowedWords, allowedWords_eq_15]
  decide +kernel

private theorem allowedWords_eq_17 : allowedWords 17 = decodedWords 17 (wordCodes 17) := by
  rw [allowedWords, allowedWords_eq_16]
  decide +kernel

-- A transition of equal rank belongs to one of the five periodic cycles.
private theorem edge_check {w : List ℕ} (hw : w ∈ allowedWords 17) :
    vertexRank w.tail ≤ vertexRank (w.take 16) ∧
      (vertexRank w.tail = vertexRank (w.take 16) → ∃ i : Fin 18, w = phaseWord i 17) := by
  have H : (allowedWords 17).all (fun w => decide
      (vertexRank w.tail ≤ vertexRank (w.take 16) ∧
        (vertexRank w.tail = vertexRank (w.take 16) → ∃ i : Fin 18, w = phaseWord i 17))) =
      true := by
    rw [allowedWords_eq_17]
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H w hw)

end

private theorem phaseWord_take (i : Phase) (n : ℕ) :
    (phaseWord i (n + 1)).take n = phaseWord i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change phaseDigit i :: (phaseWord (phaseNext i) (n + 1)).take n = _
    rw [ih]
    rfl

private theorem eventually_phase {x : ℝ} (hx : Irrational x)
    (hl : nLagrangeApproximability 1 x < ((29993 / 10000 : ℝ) : EReal)) :
    ∃ N : ℕ, ∃ i : Phase, ∀ j : ℕ, digitCF x (N + j) = (phaseDigit (phaseNext^[j] i) : ℤ) := by
  classical
  have hd : ∀ᶠ j : ℕ in atTop, digitCF x j ≤ 2 := by
    by_contra! h
    have h₁ : ∃ᶠ n in atTop, (3 : ℤ) ≤ digitCF x n := h.mono fun n hn => by omega
    have h₃ := three_le_lagrange_of_frequent_large_digits hx h₁
    have hlt : ((29993 / 10000 : ℝ) : EReal) < 3 := by
      change ((29993 / 10000 : ℝ) : EReal) < ((3 : ℝ) : EReal)
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    exact not_le_of_gt (hl.trans hlt) h₃
  rw [limsup_cut hx] at hl
  have hc := (eventually_lt_of_limsup_lt hl).mono fun n hn => EReal.coe_lt_coe_iff.mp hn
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hd.and hc)
  let rank (n : ℕ) := vertexRank (word x (A + n + 1) 16)
  have he (k : ℕ) : word x (A + k + 1) 17 ∈ allowedWords 17 :=
    word_allowed hx (A + k) 17 (fun j hj => (hA (j + 1) (by omega)).1)
      (fun j hj => (hA j (by omega)).2)
  have hhead (k : ℕ) : (word x (A + k + 1) 17).take 16 = word x (A + k + 1) 16 :=
    word_take _ _ _ _ (by decide)
  have htail (k : ℕ) : (word x (A + k + 1) 17).tail = word x (A + (k + 1) + 1) 16 := by
    change word x (A + k + 1 + 1) 16 = _
    rw [show A + k + 1 + 1 = A + (k + 1) + 1 by omega]
  have hr : Antitone rank := antitone_nat_of_succ_le fun k => by
    have := (edge_check (he k)).1
    rwa [hhead, htail] at this
  have hex : ∃ r, ∃ k, rank k = r := ⟨rank 0, 0, rfl⟩
  let m := Nat.find hex
  obtain ⟨M, hM⟩ : ∃ k, rank k = m := Nat.find_spec hex
  have hcon (j : ℕ) : rank (M + j) = m := by
    apply le_antisymm
    · rw [← hM]
      exact hr (Nat.le_add_right _ _)
    · exact Nat.find_min' hex ⟨M + j, rfl⟩
  have heq (j : ℕ) : ∃ i : Phase, word x (A + (M + j) + 1) 17 = phaseWord i 17 := by
    apply (edge_check (he (M + j))).2
    rw [hhead, htail]
    change rank (M + j + 1) = rank (M + j)
    rw [Nat.add_assoc, hcon, hcon]
  obtain ⟨i, hi⟩ := heq 0
  have hp (j : ℕ) : word x (A + (M + j) + 1) 17 = phaseWord (phaseNext^[j] i) 17 := by
    induction j with
    | zero => exact hi
    | succ j ih =>
      obtain ⟨i', hi'⟩ := heq (j + 1)
      have hh := congrArg List.tail ih
      rw [htail, phaseWord, List.tail_cons, ← Nat.add_assoc] at hh
      have hh' := congrArg (List.take 16) hi'
      rw [hhead, phaseWord_take] at hh'
      rw [hi', Function.iterate_succ_apply', phase_word_injective (hh'.symm.trans hh)]
  refine ⟨A + M + 1, i, fun j => ?_⟩
  have hdj := congrArg (fun w : List ℕ => w.head!) (hp j)
  simp only [word, phaseWord, List.head!_cons] at hdj
  have hpos := digitCF_pos hx (A + (M + j))
  have he' : digitCF x (A + (M + j) + 1) = (phaseDigit (phaseNext^[j] i) : ℤ) := by
    rw [← hdj, digitNat, Int.toNat_of_nonneg (by omega)]
  convert he' using 2
  omega

private abbrev MarkoffIndex := Fin 5

private def phaseIndex (i : Phase) : MarkoffIndex :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val < 6 then 2
  else if i.val < 12 then 3 else 4

private def startPhase (k : MarkoffIndex) : Phase := [0, 1, 2, 6, 12][k.val]!

private def disc (k : MarkoffIndex) : ℤ := [5, 8, 221, 1517, 7565][k.val]!

private def markoffNumber (k : MarkoffIndex) : ℤ := [1, 1, 5, 13, 29][k.val]!

private def rootFloor (k : MarkoffIndex) : ℤ := [2, 2, 14, 38, 86][k.val]!

private def phaseP (i : Phase) : ℤ :=
  [1, 2, 11, 9, 5, 9, 29, 23, 15, 19, 15, 23, 63, 53, 29, 53, 63, 61][i.val]!

private def phaseQ (i : Phase) : ℤ :=
  [2, 2, 10, 14, 14, 10, 26, 38, 34, 34, 38, 26, 58, 82, 82, 58, 62, 62][i.val]!

private noncomputable def phaseRoot (i : Phase) (signedRoot : ℝ → ℝ := id) : ℝ :=
  ((phaseP i : ℝ) + signedRoot (Real.sqrt (disc (phaseIndex i) : ℤ))) / phaseQ i

private theorem rootFloor_bounds (k : MarkoffIndex) :
    (rootFloor k : ℝ) ≤ Real.sqrt (disc k : ℤ) ∧
      Real.sqrt (disc k : ℤ) < (rootFloor k : ℝ) + 1 := by
  have h : ∀ k : Fin 5, 0 ≤ rootFloor k ∧
      rootFloor k ^ 2 ≤ disc k ∧ disc k < (rootFloor k + 1) ^ 2 := by decide +kernel
  obtain ⟨h₀, h₁, h₂⟩ := h k
  refine ⟨(Real.le_sqrt (by exact_mod_cast h₀) (by exact_mod_cast le_trans (sq_nonneg _) h₁)).mpr
      (by exact_mod_cast h₁),
    (Real.sqrt_lt (by exact_mod_cast le_trans (sq_nonneg _) h₁)
      (by exact_mod_cast (show 0 ≤ rootFloor k + 1 by omega))).mpr (by exact_mod_cast h₂)⟩

private theorem disc_pos (k : MarkoffIndex) : 0 < disc k := by
  have h : ∀ k : Fin 5, 0 < disc k := by decide +kernel
  exact h k

private theorem nonsquare_of_strict_between {d m : ℤ} (hm : 0 ≤ m)
    (hl : m ^ 2 < d) (hu : d < (m + 1) ^ 2) : ¬ IsSquare d := by
  rintro ⟨a, ha⟩
  have he : |a| ^ 2 = d := by rw [sq_abs, ha, sq]
  by_cases h : |a| ≤ m
  · have := pow_le_pow_left₀ (abs_nonneg a) h 2
    omega
  · have := pow_le_pow_left₀ (by omega : 0 ≤ m + 1) (by omega : m + 1 ≤ |a|) 2
    omega

private theorem disc_nonsquare (k : MarkoffIndex) : ¬ IsSquare (disc k) := by
  have h : ∀ k : Fin 5, 0 ≤ rootFloor k ∧
      rootFloor k ^ 2 < disc k ∧ disc k < (rootFloor k + 1) ^ 2 := by decide +kernel
  exact nonsquare_of_strict_between (h k).1 (h k).2.1 (h k).2.2

private theorem phaseQ_pos (i : Phase) : 0 < phaseQ i := by
  have h : ∀ i : Fin 18, 0 < phaseQ i := by decide +kernel
  exact h i

private theorem phaseRoot_irr (i : Phase) : Irrational (phaseRoot i) :=
  (((irrational_sqrt_intCast_iff_of_nonneg (disc_pos _).le).mpr (disc_nonsquare _)).intCast_add
    _).div_intCast (phaseQ_pos i).ne'

private theorem phaseRoot_digit (i : Phase) : ⌊phaseRoot i⌋ = (phaseDigit i : ℤ) := by
  have h : ∀ i : Fin 18, (phaseDigit i : ℤ) * phaseQ i ≤ phaseP i + rootFloor (phaseIndex i) ∧
      phaseP i + rootFloor (phaseIndex i) + 1 ≤ (phaseDigit i + 1 : ℤ) * phaseQ i := by
    decide +kernel
  have hQ : (0 : ℝ) < phaseQ i := by exact_mod_cast phaseQ_pos i
  have hr := rootFloor_bounds (phaseIndex i)
  apply Int.floor_eq_iff.mpr
  change _ ≤ (phaseP i + Real.sqrt (disc (phaseIndex i) : ℤ)) / phaseQ i ∧
    (phaseP i + Real.sqrt (disc (phaseIndex i) : ℤ)) / phaseQ i < _
  rw [le_div_iff₀ hQ, div_lt_iff₀ hQ]
  have h₁ : (phaseDigit i : ℝ) * phaseQ i ≤ phaseP i + rootFloor (phaseIndex i) := by
    exact_mod_cast (h i).1
  have h₂ : (phaseP i : ℝ) + rootFloor (phaseIndex i) + 1 ≤ (phaseDigit i + 1 : ℝ) * phaseQ i := by
    exact_mod_cast (h i).2
  push_cast
  constructor <;> linarith [hr.1, hr.2]

private theorem phaseRoot_step (i : Phase) :
    stepCF (phaseRoot i) = phaseRoot (phaseNext i) ∧
      (phaseRoot i Neg.neg - phaseDigit i)⁻¹ = phaseRoot (phaseNext i) Neg.neg := by
  let k := phaseIndex i
  have H : ∀ i : Fin 18, phaseIndex (phaseNext i) = phaseIndex i ∧
      phaseP (phaseNext i) = (phaseDigit i : ℤ) * phaseQ i - phaseP i ∧
      phaseQ (phaseNext i) = (disc (phaseIndex i) - phaseP (phaseNext i) ^ 2) / phaseQ i ∧
      phaseQ i ∣ disc (phaseIndex i) - phaseP i ^ 2 := by decide +kernel
  have hf := phaseRoot_digit i
  have hf' : ⌊((phaseP i : ℝ) + Real.sqrt (disc k : ℤ)) / phaseQ i⌋ = (phaseDigit i : ℤ) := hf
  have hstep : GenContFract.surdCFStep (disc k) (phaseP i, phaseQ i) =
      (phaseP (phaseNext i), phaseQ (phaseNext i)) := by
    simp only [GenContFract.surdCFStep, hf']
    rw [← (H i).2.1, ← (H i).2.2.1]
  have spec := (GenContFract.surdCFStep_spec (disc_nonsquare k)
    (phaseP i, phaseQ i) (phaseQ_pos i).ne' (H i).2.2.2).2.2
  dsimp only at spec
  rw [hstep] at spec
  have hd : (0 : ℝ) ≤ disc k := by exact_mod_cast (disc_pos k).le
  have hsq := Real.sq_sqrt hd
  have hn : (-Real.sqrt (disc k : ℤ)) ^ 2 = (disc k : ℤ) := by rw [neg_sq, hsq]
  rw [hf'] at spec
  constructor
  · rw [stepCF, Int.fract, hf]
    simpa only [phaseRoot, k, (H i).1, id_eq, Int.cast_natCast] using spec _ hsq
  · simpa only [phaseRoot, k, (H i).1, id_eq, Int.cast_natCast] using spec _ hn

private theorem phase_step_digit (i : Phase) (j : ℕ) :
    tailCF (phaseRoot i) j = phaseRoot (phaseNext^[j] i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tailCF_next, Function.iterate_succ_apply', ih, (phaseRoot_step _).1]

private theorem phaseReach (i : Phase) :
    ∃ j : Fin 6, phaseNext^[j.val] i = startPhase (phaseIndex i) := by
  have h : ∀ i : Fin 18, ∃ j : Fin 6,
      phaseNext^[j.val] i = startPhase (phaseIndex i) := by decide +kernel
  exact h i

private theorem classical_orbit_below_cut {x : ℝ} (hx : Irrational x)
    (hl : nLagrangeApproximability 1 x < ((29993 / 10000 : ℝ) : EReal)) :
    ∃ j : MarkoffIndex, InOrbit x (phaseRoot (startPhase j)) := by
  obtain ⟨N, i, h⟩ := eventually_phase hx hl
  have hd (j : ℕ) : digitCF (tailCF x N) j = (phaseDigit (phaseNext^[j] i) : ℤ) := by
    simpa only [digitCF, Nat.add_comm N j, tailCF_add x j N] using h j
  have hr : tailCF x N = phaseRoot i := by
    apply unique_bounded_tail
    · intro j
      rw [hd, digitCF, phase_step_digit, phaseRoot_digit]
    · intro j
      rw [hd]
      have H : ∀ i : Fin 18, 1 ≤ phaseDigit i ∧ phaseDigit i ≤ 2 := by decide +kernel
      exact ⟨by exact_mod_cast (H _).1, by exact_mod_cast (H _).2⟩
  obtain ⟨j, hj⟩ := phaseReach i
  refine ⟨phaseIndex i, orbit_of_tailCF hx (phaseRoot_irr _) (j.val + N)
    ⟨1, 0, 0, 1, by decide, ?_⟩⟩
  simp only [Mobius, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add, div_one]
  rw [tailCF_add, hr, phase_step_digit, hj]

private theorem phaseIndex_iterate (i : Phase) (n : ℕ) :
    phaseIndex (phaseNext^[n] i) = phaseIndex i := by
  have h : ∀ i : Fin 18, phaseIndex (phaseNext i) = phaseIndex i := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', h, ih]

private theorem phaseDigit_bounds (i : Phase) : 1 ≤ phaseDigit i ∧ phaseDigit i ≤ 2 := by
  have h : ∀ i : Fin 18, 1 ≤ phaseDigit i ∧ phaseDigit i ≤ 2 := by decide +kernel
  exact h i

private theorem negative_conjugate_bounds (i : Phase) :
    0 ≤ -phaseRoot i Neg.neg ∧ -phaseRoot i Neg.neg ≤ 1 := by
  have H : ∀ i : Fin 18, phaseP i ≤ rootFloor (phaseIndex i) ∧
      rootFloor (phaseIndex i) + 1 ≤ phaseP i + phaseQ i := by decide +kernel
  have hr := rootFloor_bounds (phaseIndex i)
  have hQ : (0 : ℝ) < phaseQ i := by exact_mod_cast phaseQ_pos i
  have h₁ : (phaseP i : ℝ) ≤ rootFloor (phaseIndex i) := by exact_mod_cast (H i).1
  have h₂ : (rootFloor (phaseIndex i) : ℝ) + 1 ≤ phaseP i + phaseQ i := by
    exact_mod_cast (H i).2
  simp only [phaseRoot, ← neg_div, le_div_iff₀ hQ, div_le_iff₀ hQ]
  exact ⟨by linarith only [hr.1, h₁], by linarith only [hr.2, h₂]⟩

private theorem negative_conjugate_next (i : Phase) :
    -phaseRoot (phaseNext i) Neg.neg = 1 / ((phaseDigit i : ℝ) + -phaseRoot i Neg.neg) := by
  rw [← (phaseRoot_step i).2, ← inv_neg, one_div]
  congr 1
  ring

private noncomputable def classValue (k : MarkoffIndex) : ℝ :=
  Real.sqrt (disc k : ℤ) / markoffNumber k

private def periodLength (k : MarkoffIndex) : ℕ := [1, 1, 4, 6, 6][k.val]!

private theorem phase_cut_converges (i : Phase) :
    Tendsto (fun n => |pastCF (phaseRoot i) n + phaseRoot (phaseNext^[n + 1] i) Neg.neg|)
      atTop (𝓝 0) := by
  let x := phaseRoot i
  let yy (n : ℕ) := -phaseRoot (phaseNext^[n + 1] i) Neg.neg
  let d (n : ℕ) := (phaseDigit (phaseNext^[n + 1] i) : ℝ)
  have ha (n : ℕ) : 1 ≤ d n ∧ d n ≤ 2 := by
    unfold d
    exact ⟨by exact_mod_cast (phaseDigit_bounds _).1, by exact_mod_cast (phaseDigit_bounds _).2⟩
  have hb (n : ℕ) : (1 / 3 : ℝ) ≤ yy n := by
    rw [show yy n = -phaseRoot (phaseNext^[n + 1] i) Neg.neg by rfl,
      Function.iterate_succ_apply', negative_conjugate_next]
    have h₁ : (1 : ℝ) ≤ phaseDigit (phaseNext^[n] i) := by exact_mod_cast (phaseDigit_bounds _).1
    have h₂ : (phaseDigit (phaseNext^[n] i) : ℝ) ≤ 2 := by exact_mod_cast (phaseDigit_bounds _).2
    obtain ⟨hz, hz'⟩ := negative_conjugate_bounds (phaseNext^[n] i)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hpast (n : ℕ) : pastCF x (n + 1) = 1 / (d n + pastCF x n) := by
    rw [pastCF, digitCF, phase_step_digit, phaseRoot_digit, Int.cast_natCast]
  have hy (n : ℕ) : yy (n + 1) = 1 / (d n + yy n) := by
    dsimp only [yy, d]
    rw [Function.iterate_succ_apply', negative_conjugate_next]
  have hdec (n : ℕ) : |pastCF x (n + 1) - yy (n + 1)| ≤
      (3 / 4 : ℝ) * |pastCF x n - yy n| := by
    let u := d n + pastCF x n
    let v := d n + yy n
    have h₁ : 1 ≤ u := by dsimp [u]; linarith [(ha n).1, (pastCF_bounds (phaseRoot_irr i) n).1]
    have h₂ : (4 / 3 : ℝ) ≤ v := by dsimp [v]; linarith [(ha n).1, hb n]
    have h₀ : 0 < u * v := mul_pos (by linarith) (by linarith)
    rw [hpast, hy]
    change |1 / u - 1 / v| ≤ _
    rw [div_sub_div _ _ (by linarith : u ≠ 0) (by linarith : v ≠ 0),
      one_mul, mul_one, abs_div, abs_of_pos h₀]
    have he : v - u = -(pastCF x n - yy n) := by dsimp [u, v]; ring
    rw [he, abs_neg, div_le_iff₀ h₀]
    have hprod : (1 : ℝ) ≤ (3 / 4) * (u * v) := by
      have hh := mul_le_mul h₁ h₂ (by norm_num) (by linarith)
      linarith
    calc
      _ = 1 * |pastCF x n - yy n| := (one_mul _).symm
      _ ≤ ((3 / 4) * (u * v)) * |pastCF x n - yy n| :=
        mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ = _ := by ring
  have hpow (n : ℕ) : |pastCF x n - yy n| ≤ (3 / 4 : ℝ) ^ n := by
    induction n with
    | zero =>
      simp only [pastCF, zero_sub, abs_neg, pow_zero]
      exact (abs_of_nonneg (negative_conjugate_bounds _).1).trans_le
        (negative_conjugate_bounds _).2
    | succ n ih =>
      rw [pow_succ, mul_comm ((3 / 4 : ℝ) ^ n)]
      exact (hdec n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  simpa only [x, yy, sub_neg_eq_add] using squeeze_zero (fun n => abs_nonneg _) hpow
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num))

-- Along a periodic tail the reversed fractions converge to the negative conjugate.
-- The maximum gap between the two conjugates recurs once per period.
private theorem classValue_eq_approximability (k : MarkoffIndex) :
    nLagrangeApproximability 1 (phaseRoot (startPhase k)) = classValue k := by
  let i := startPhase k
  let x := phaseRoot i
  let orbit (n : ℕ) := phaseNext^[n + 1] i
  let error (n : ℕ) := |pastCF x n + phaseRoot (orbit n) Neg.neg|
  have hs : ∀ k : Fin 5, phaseIndex (startPhase k) = k ∧ 0 < markoffNumber k ∧
      phaseQ (startPhase k) = 2 * markoffNumber k ∧
      0 < periodLength k ∧ phaseNext^[periodLength k] (startPhase k) = startPhase k := by
    decide +kernel
  obtain ⟨hi, hz, hQi, hperiod, hpi⟩ := hs k
  have hsep (j : Phase) (hj : phaseIndex j = k) :
      phaseRoot j - phaseRoot j Neg.neg =
        2 * Real.sqrt (disc k : ℤ) / phaseQ j := by
    simp only [phaseRoot, hj, id_eq]
    rw [← sub_div]
    congr 1
    ring
  have hcutLE (n : ℕ) : phaseRoot (orbit n) - phaseRoot (orbit n) Neg.neg ≤ classValue k := by
    have hj : phaseIndex (orbit n) = k := (phaseIndex_iterate _ _).trans hi
    have H : ∀ j : Fin 18, 2 * markoffNumber (phaseIndex j) ≤ phaseQ j := by decide +kernel
    have hb : 2 * (markoffNumber k : ℝ) ≤ phaseQ (orbit n) := by
      exact_mod_cast hj ▸ H (orbit n)
    have hpos : (0 : ℝ) < markoffNumber k := by exact_mod_cast hz
    rw [hsep _ hj, classValue]
    apply (div_le_div_iff₀ (by exact_mod_cast phaseQ_pos (orbit n)) hpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (disc k : ℤ))]
  have hcutEQ (n : ℕ) (hn : orbit n = i) :
      phaseRoot (orbit n) - phaseRoot (orbit n) Neg.neg = classValue k := by
    rw [hn, hsep _ hi, classValue, hQi]
    push_cast
    ring
  have hnear {e : ℝ} (he : 0 < e) : ∀ᶠ n in atTop, error n < e :=
    (phase_cut_converges i).eventually_lt_const he
  have hT (n : ℕ) : tailCF x (n + 1) = phaseRoot (orbit n) :=
    phase_step_digit i (n + 1)
  rw [limsup_cut (phaseRoot_irr i)]
  apply le_antisymm
  · apply (limsup_le_iff).mpr
    intro b hb
    obtain ⟨c, hc, hcb⟩ := EReal.exists_between_coe_real hb
    have he : 0 < c - classValue k := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)
    filter_upwards [hnear he] with n hn
    apply lt_trans _ hcb
    apply EReal.coe_lt_coe_iff.mpr
    change tailCF x (n + 1) + pastCF x n < c
    rw [hT n]
    have hh := le_abs_self (pastCF x n + phaseRoot (orbit n) Neg.neg)
    change |pastCF x n + phaseRoot (orbit n) Neg.neg| < c - classValue k at hn
    linarith only [hh, hn, hcutLE n]
  · by_contra! hbad
    obtain ⟨c, hc, hcv⟩ := EReal.exists_between_coe_real hbad
    have he : 0 < classValue k - c := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hcv)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hnear he).and (eventually_lt_of_limsup_lt hc))
    let n := (N + 1) * periodLength k - 1
    have hnle : N ≤ n := by
      have hh := Nat.le_mul_of_pos_right (N + 1) hperiod
      dsimp [n]
      omega
    have hne : (N + 1) * periodLength k ≠ 0 := Nat.mul_ne_zero (by omega) hperiod.ne'
    have hcycle : orbit n = i := by
      dsimp only [orbit, n]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ (N + 1) * periodLength k)]
      have hPeriodic : Function.IsPeriodicPt phaseNext (periodLength k) i := hpi
      exact (hPeriodic.const_mul (N + 1)).eq
    obtain ⟨h₁, h₂⟩ := hN n hnle
    have h₂' := EReal.coe_lt_coe_iff.mp h₂
    change tailCF x (n + 1) + pastCF x n < c at h₂'
    rw [hT n] at h₂'
    have hh := neg_abs_le (pastCF x n + phaseRoot (orbit n) Neg.neg)
    change |pastCF x n + phaseRoot (orbit n) Neg.neg| < classValue k - c at h₁
    linarith only [h₁, h₂', hh, hcutEQ n hcycle]

private def markoffC (k : MarkoffIndex) : ℤ := [-1, -1, -5, -13, -31][k.val]!

private theorem phase_quadratic (k : MarkoffIndex) :
    let x := phaseRoot (startPhase k)
    (markoffNumber k : ℝ) * x ^ 2 - phaseP (startPhase k) * x + markoffC k = 0 := by
  intro x
  have H : ∀ k : Fin 5, phaseIndex (startPhase k) = k ∧ 0 < markoffNumber k ∧
      phaseQ (startPhase k) = 2 * markoffNumber k ∧
      phaseP (startPhase k) ^ 2 - 4 * markoffNumber k * markoffC k = disc k := by
    decide +kernel
  obtain ⟨hi, hn, hQ, hD⟩ := H k
  have hn' : (0 : ℝ) < markoffNumber k := by exact_mod_cast hn
  have hD' : (phaseP (startPhase k) : ℝ) ^ 2 - 4 * markoffNumber k * markoffC k =
      disc k := by exact_mod_cast hD
  have hs : Real.sqrt (disc k : ℤ) ^ 2 = disc k :=
    Real.sq_sqrt (by exact_mod_cast (disc_pos k).le)
  simp only [x, phaseRoot, hi, hQ, id_eq]
  push_cast
  field_simp [hn'.ne']
  linear_combination hs - hD'

private theorem different_discs {i j : MarkoffIndex} (h : i ≠ j) :
    ¬ IsSquare (disc i * disc j) := by
  let m (i j : MarkoffIndex) : ℤ := Nat.sqrt (disc i * disc j).toNat
  have H : ∀ i j : Fin 5, i ≠ j → 0 ≤ m i j ∧
      m i j ^ 2 < disc i * disc j ∧ disc i * disc j < (m i j + 1) ^ 2 := by
    decide +kernel
  obtain ⟨h₀, h₁, h₂⟩ := H i j h
  exact nonsquare_of_strict_between h₀ h₁ h₂

private theorem classValue_injective : Function.Injective classValue := by
  intro i j he
  by_contra hne
  have H : ∀ k : Fin 5, 0 < markoffNumber k := by decide +kernel
  have h₁ := (Real.sq_sqrt (by exact_mod_cast (disc_pos i).le) :
    Real.sqrt (disc i : ℤ) ^ 2 = disc i)
  have h₂ := (Real.sq_sqrt (by exact_mod_cast (disc_pos j).le) :
    Real.sqrt (disc j : ℤ) ^ 2 = disc j)
  have hi : (markoffNumber i : ℝ) ≠ 0 := by exact_mod_cast (H i).ne'
  have hj : (markoffNumber j : ℝ) ≠ 0 := by exact_mod_cast (H j).ne'
  have hh : Real.sqrt (disc i : ℤ) * markoffNumber j =
      Real.sqrt (disc j : ℤ) * markoffNumber i := (div_eq_div_iff hi hj).mp he
  have he' := congrArg (fun x : ℝ => x ^ 2) hh
  rw [mul_pow, mul_pow, h₁, h₂] at he'
  have hm : markoffNumber j ^ 2 * disc i = markoffNumber i ^ 2 * disc j := by
    exact_mod_cast (show (markoffNumber j : ℝ) ^ 2 * disc i =
      (markoffNumber i : ℝ) ^ 2 * disc j by simpa only [mul_comm] using he')
  exact nonsquare_discriminant_product (disc_pos j) (disc_pos i) (different_discs hne)
    (H i).ne' hm

private theorem classValue_below_cut (k : MarkoffIndex) : classValue k < 29993 / 10000 := by
  have H : ∀ k : Fin 5, 0 < markoffNumber k ∧
      (disc k : ℚ) < (29993 / 10000 * markoffNumber k) ^ 2 := by decide +kernel
  have hn : (0 : ℝ) < markoffNumber k := by exact_mod_cast (H k).1
  rw [classValue, div_lt_iff₀ hn]
  apply (Real.sqrt_lt (by exact_mod_cast (disc_pos k).le) (by positivity)).mpr
  have h := Rat.cast_lt (K := ℝ).mpr (H k).2
  push_cast at h
  norm_num at h ⊢
  exact h

-- A rational fractional linear transformation preserves the quadratic field of its argument.
-- The five discriminants therefore force both tails into the same orbit.
private theorem classValue_mem_iff_fixed (p : ℕ) (hp : p.Prime) (k : MarkoffIndex) :
    classValue k ∈ nLagrangeSpectrum p ↔ ∃ a b c d : ℤ, |a * d - b * c| = p ∧
      Mobius a b c d (phaseRoot (startPhase k)) = phaseRoot (startPhase k) := by
  constructor
  · intro hm
    obtain ⟨x, hx, hv⟩ := (mem_nLagrangeSpectrum _ _).mp hm
    have hpx : Irrational ((p : ℝ) * x) := irrational_natCast_mul_iff.mpr ⟨hp.ne_zero, hx⟩
    rw [prime_approximability hp hx] at hv
    have hlt := EReal.coe_lt_coe_iff.mpr (classValue_below_cut k)
    obtain ⟨i, hi⟩ := classical_orbit_below_cut hx ((hv ▸ le_max_left _ _).trans_lt hlt)
    obtain ⟨j, hj⟩ := classical_orbit_below_cut hpx ((hv ▸ le_max_right _ _).trans_lt hlt)
    obtain ⟨a, b, c, d, hdet, hmap⟩ :=
      scaled_orbits_comp hp (phaseRoot_irr _) (phaseRoot_irr _) hi hj
    have hn : a * d - b * c ≠ 0 := by
      intro hn
      simp [hn] at hdet
      exact hp.ne_zero (by exact_mod_cast hdet.symm)
    have hsame : i = j := by
      by_contra hne
      have H : ∀ k : Fin 5, markoffNumber k ≠ 0 ∧
          (-phaseP (startPhase k)) ^ 2 - 4 * markoffNumber k * markoffC k = disc k := by
        decide +kernel
      have hquad (k : MarkoffIndex) :
          (markoffNumber k : ℝ) * phaseRoot (startPhase k) ^ 2 +
            (-phaseP (startPhase k) : ℤ) * phaseRoot (startPhase k) + markoffC k = 0 := by
        push_cast
        linear_combination phase_quadratic k
      obtain ⟨u, v, hv₀, he⟩ := mobius_preserves_quadratic_field
        (phaseRoot_irr _) hn hmap.symm (H i).1 (hquad i) (hquad j)
      rw [(H i).2, (H j).2] at he
      exact nonsquare_discriminant_product (disc_pos j) (disc_pos i) (different_discs hne) hv₀ he
    subst j
    rw [orbit_approximability (phaseRoot_irr _) hi, orbit_approximability (phaseRoot_irr _) hj,
      max_self, classValue_eq_approximability] at hv
    have e := classValue_injective (EReal.coe_injective hv)
    subst i
    exact ⟨a, b, c, d, hdet, hmap⟩
  · rintro ⟨a, b, c, d, hdet, hmap⟩
    let y := phaseRoot (startPhase k)
    have hy : Irrational y := phaseRoot_irr _
    obtain ⟨x, hx, hpx⟩ := scaled_orbits_of_fixed hp hy hdet hmap
    refine (mem_nLagrangeSpectrum _ _).mpr ⟨x, orbit_irrational hy hx, ?_⟩
    rw [prime_approximability hp (orbit_irrational hy hx), orbit_approximability hy hx,
      orbit_approximability hy hpx, max_self, classValue_eq_approximability]

private theorem classValue_mem_iff_formNorm {p : ℕ} (hp : p.Prime) (k : MarkoffIndex) :
    classValue k ∈ nLagrangeSpectrum p ↔ ∃ u v : ℤ,
      |u ^ 2 + phaseP (startPhase k) * u * v + markoffNumber k * markoffC k * v ^ 2| = p := by
  rw [classValue_mem_iff_fixed p hp k]
  let A := markoffNumber k
  let P := phaseP (startPhase k)
  let C := markoffC k
  let y := phaseRoot (startPhase k)
  have hy : Irrational y := phaseRoot_irr _
  have hq : (A : ℝ) * y ^ 2 - P * y + C = 0 := phase_quadratic k
  have H : ∀ k : Fin 5, 0 < markoffNumber k ∧
      ∃ r s : Fin 100, markoffNumber k * (r : ℤ) =
        phaseP (startPhase k) * (s : ℤ) + 1 := by decide +kernel
  have hA : A ≠ 0 := (H k).1.ne'
  obtain ⟨r₀, s₀, hbez⟩ := (H k).2
  let r : ℤ := r₀.val
  let s : ℤ := s₀.val
  change A * r = P * s + 1 at hbez
  change (∃ a b c d : ℤ, |a * d - b * c| = p ∧ Mobius a b c d y = y) ↔
    ∃ u v : ℤ, |u ^ 2 + P * u * v + A * C * v ^ 2| = p
  constructor
  · rintro ⟨a, b, c, d, hd, he⟩
    have hn : (c : ℝ) * y + d ≠ 0 := linear_ne_zero hy (by
      by_contra! h
      simp [h.1, h.2] at hd
      exact hp.ne_zero (by exact_mod_cast hd.symm))
    have he' := (div_eq_iff hn).mp he
    have hl : ((A * (a - d) - c * P : ℤ) : ℝ) * y + (A * b + c * C : ℤ) = 0 := by
      push_cast
      linear_combination (A : ℝ) * he' + (c : ℝ) * hq
    have hh : A * (a - d) - c * P = 0 ∧ A * b + c * C = 0 := by
      by_cases hz : A * (a - d) - c * P = 0
      · exact ⟨hz, by_contra fun h => linear_ne_zero hy (.inr h) hl⟩
      · exact False.elim (linear_ne_zero hy (.inl hz) hl)
    let v := c * r - (a - d) * s
    have hv : A * v = c := by
      dsimp [v]
      linear_combination c * hbez - s * hh.1
    have ha : a = d + P * v := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show A * (a - (d + P * v)) = 0 by
        linear_combination hh.1 - P * hv)).resolve_left hA
    have hb : b = -C * v := by
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show A * (b - -C * v) = 0 by
        linear_combination hh.2 + C * hv)).resolve_left hA
    refine ⟨d, v, ?_⟩
    rw [← hv, ha, hb] at hd
    convert hd using 2
    ring
  · rintro ⟨u, v, hnorm⟩
    have hden : (((A * v : ℤ) : ℝ) * y + u) ≠ 0 := linear_ne_zero hy (by
      by_contra! h
      have hv := (mul_eq_zero.mp h.1).resolve_left hA
      simp [h.2, hv] at hnorm
      exact hp.ne_zero (by exact_mod_cast hnorm.symm))
    refine ⟨u + P * v, -C * v, A * v, u, ?_, (div_eq_iff hden).mpr ?_⟩
    · convert hnorm using 2
      ring
    · push_cast
      linear_combination -(v : ℝ) * hq

private abbrev formVal (a b c x y : ℤ) := a * x ^ 2 + b * x * y + c * y ^ 2

private def HasForm (D p a : ℤ) : Prop :=
  ∃ b c x y : ℤ, b ^ 2 - 4 * a * c = D ∧ |formVal a b c x y| = p

-- Minimize the positive leading coefficient among all forms representing the signed prime.
-- Translating the first variable centers the middle coefficient, and swapping the variables
-- bounds the leading coefficient by the absolute value of the last one.
private theorem small_form {D : ℤ} {p : ℕ} (hp : 0 < p) (hn : ¬ IsSquare D)
    (h : HasForm D p p) : ∃ a b c x y : ℤ, 0 < a ∧ |b| ≤ a ∧ a ≤ |c| ∧
      b ^ 2 - 4 * a * c = D ∧ |formVal a b c x y| = p := by
  classical
  let P (n : ℕ) := 0 < n ∧ HasForm D p n
  have hex : ∃ n, P n := ⟨p, hp, h⟩
  let a : ℤ := Nat.find hex
  obtain ⟨ha₀, b, c, x, y, hD, hpval⟩ := Nat.find_spec hex
  have ha : 0 < a := Int.natCast_pos.mpr ha₀
  let t := (b + a) / (2 * a)
  let B := b - 2 * a * t
  let C := c - b * t + a * t ^ 2
  let X := x + t * y
  have hB : |B| ≤ a := by
    have he := Int.emod_add_mul_ediv (b + a) (2 * a)
    have hlo := Int.emod_nonneg (b + a) (show 2 * a ≠ 0 by omega)
    have hhi := Int.emod_lt_of_pos (b + a) (show 0 < 2 * a by omega)
    dsimp [B, t]
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hd : B ^ 2 - 4 * a * C = D := by
    dsimp [B, C]
    change b ^ 2 - 4 * a * c = D at hD
    linear_combination hD
  have hv : |formVal a B C X y| = p := by
    convert hpval using 2
    dsimp [formVal, X, B, C, a]
    ring
  have hC : C ≠ 0 := by
    intro hz
    exact hn ⟨B, by simpa [hz, sq] using hd.symm⟩
  have hCand : HasForm D p (C.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_or_gt 0 C with hc | hc
    · rw [abs_of_nonneg hc]
      refine ⟨B, a, y, X, by linear_combination hd, ?_⟩
      convert hv using 2
      dsimp [formVal]
      ring
    · rw [abs_of_neg hc]
      refine ⟨-B, -a, y, X, by linear_combination hd, ?_⟩
      rw [← abs_neg (formVal a B C X y)] at hv
      convert hv using 2
      dsimp [formVal]
      ring
  have hmin := Nat.find_min' hex (show P C.natAbs from ⟨Int.natAbs_pos.mpr hC, hCand⟩)
  refine ⟨a, B, C, X, y, ha, hB, ?_, hd, hv⟩
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr hmin

private def Res (qs : List ℕ) (z : ℤ) : Prop :=
  ∀ q ∈ qs, IsSquare (z : ZMod q)

private def SignedNorm (K z : ℤ) : Prop := ∃ x y : ℤ, |x ^ 2 + x * y - K * y ^ 2| = z

private theorem abs_square_iff (z : ℤ) {q : ℕ} (hs : IsSquare (-1 : ZMod q)) :
    IsSquare ((|z| : ℤ) : ZMod q) ↔ IsSquare (z : ZMod q) := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Int.cast_neg]
    exact ⟨fun hz => by simpa using hs.mul hz, fun hz => by simpa using hs.mul hz⟩

private theorem square_factor {F : Type*} [Field F] {a z w : F} (ht : (2 : F) ≠ 0)
    (h : w ^ 2 = 4 * a * z) (hz : IsSquare z) (hz₀ : z ≠ 0) : IsSquare a := by
  obtain ⟨r, rfl⟩ := hz
  have hr : r ≠ 0 := fun e => hz₀ (by simp [e])
  refine ⟨w / (2 * r), ?_⟩
  field_simp
  linear_combination -h

private theorem square_identity {q : ℕ} {a b c D : ℤ} (x y : ℤ)
    (hf : b ^ 2 - 4 * a * c = D) (hq : (D : ZMod q) = 0) :
    ((2 * a * x + b * y : ℤ) : ZMod q) ^ 2 =
      4 * (a : ZMod q) * (formVal a b c x y : ℤ) := by
  have hd := congrArg (fun z : ℤ => (z : ZMod q)) hf
  change ((b ^ 2 - 4 * a * c : ℤ) : ZMod q) = _ at hd
  rw [hq] at hd
  change _ = 4 * (a : ZMod q) * ((a * x ^ 2 + b * x * y + c * y ^ 2 : ℤ) : ZMod q)
  push_cast at hd ⊢
  linear_combination (y : ZMod q) ^ 2 * hd

private theorem two_ne_zero_mod {q : ℕ} (hq : q.Prime) (h : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  change ((2 : ℕ) : ZMod q) ≠ 0
  exact fun e => h ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff ..).mp e))

private theorem initial_form {K : ℤ} {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (hs : IsSquare ((4 * K + 1 : ℤ) : ZMod p)) : HasForm (4 * K + 1) p p := by
  have : Fact p.Prime := ⟨hp⟩
  have ht := two_ne_zero_mod hp h₂
  obtain ⟨s, hs⟩ := hs
  let r := (s - 1) / 2
  have hr : r ^ 2 + r - (K : ZMod p) = 0 := by
    dsimp [r]
    push_cast at hs
    field_simp
    linear_combination -hs
  let z : ℤ := r.val
  have hdiv : (p : ℤ) ∣ z ^ 2 + z - K :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa [z] using hr)
  obtain ⟨c, hc⟩ := hdiv
  exact ⟨2 * z + 1, c, 1, 0, by linear_combination 4 * hc, by simp [formVal]⟩

private theorem product_square {p : ℕ} (qs : List ℕ)
    (h : ∀ q ∈ qs, IsSquare (q : ZMod p)) : IsSquare (qs.prod : ZMod p) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons, Nat.cast_mul]
    exact (h q (by simp)).mul (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

-- For these four odd discriminants the principal genus has only one class up to sign.
-- The certificate enumerates the two small coefficients. The third is determined by them.
private def PrincipalCheck (D : ℤ) (qs : List ℕ) : Prop :=
  ∀ i j : Fin 44, let a : ℤ := i.val; let b : ℤ := j.val
    0 < a → b ≤ a → 4 * a ^ 2 ≤ D - b ^ 2 → 4 * a ∣ D - b ^ 2 → Res qs a → a = 1

-- With the middle coefficient centered, the discriminant bounds the leading coefficient by 43.
private theorem reduced_lead_one {K a b c : ℤ} {qs : List ℕ}
    (hd : b ^ 2 - 4 * a * c = 4 * K + 1) (hK : 0 < K ∧ 4 * K + 1 ≤ 7565)
    (ha : 0 < a) (hb : |b| ≤ a) (hc : a ≤ |c|) (hres : Res qs a)
    (check : PrincipalCheck (4 * K + 1) qs) : a = 1 := by
  have hbs : b ^ 2 ≤ a ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hcneg : c < 0 := by
    by_contra! h
    rw [abs_of_nonneg h] at hc
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hc)]
  rw [abs_of_neg hcneg] at hc
  have hle : 4 * a ^ 2 ≤ 4 * K + 1 - b ^ 2 := by
    nlinarith [mul_nonneg ha.le (show 0 ≤ -c - a by omega)]
  have hlt : a < 44 := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ a - 44 by omega) (show 0 ≤ a + 44 by omega), sq_nonneg b]
  let i : Fin 44 := ⟨a.natAbs, by omega⟩
  let j : Fin 44 := ⟨b.natAbs, by have := Int.natCast_natAbs b; omega⟩
  have hi : (i.val : ℤ) = a := (Int.natCast_natAbs _).trans (abs_of_pos ha)
  have hj : (j.val : ℤ) = |b| := Int.natCast_natAbs _
  have hh := check i j
  dsimp only at hh
  rw [hi, hj, sq_abs] at hh
  exact hh ha hb hle ⟨-c, by linarith only [hd]⟩ hres

private theorem odd_norm_iff (K : ℤ) (qs : List ℕ) (hK : 0 < K ∧ 4 * K + 1 ≤ 7565)
    (hfac : (qs.prod : ℤ) = 4 * K + 1) (hn : ¬ IsSquare (4 * K + 1))
    (hqs : ∀ q ∈ qs, q.Prime ∧ q % 4 = 1) (h₂ : ¬ Res qs 2)
    (hram : ∀ q ∈ qs, Res qs q → ∃ i : Fin 46, |(i.val : ℤ) ^ 2 + i.val - K| = q)
    (check : PrincipalCheck (4 * K + 1) qs) {p : ℕ} (hp : p.Prime) :
    SignedNorm K p ↔ Res qs p := by
  have hzero (q : ℕ) (hm : q ∈ qs) : ((4 * K + 1 : ℤ) : ZMod q) = 0 := by
    rw [← hfac, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact List.dvd_prod hm
  constructor
  · rintro ⟨x, y, he⟩ q hm
    obtain ⟨hq, hq4⟩ := hqs q hm
    have : Fact q.Prime := ⟨hq⟩
    have hd : (1 : ℤ) ^ 2 - 4 * 1 * (-K) = 4 * K + 1 := by ring
    have h := square_identity x y hd (hzero q hm)
    have ht := two_ne_zero_mod hq (by omega)
    have hs : IsSquare ((formVal 1 1 (-K) x y : ℤ) : ZMod q) :=
      square_factor ht (by simpa using h) IsSquare.one one_ne_zero
    rw [← he]
    apply (abs_square_iff _ (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))).mpr
    simpa [formVal, sub_eq_add_neg] using hs
  · intro hres
    by_cases hm : p ∈ qs
    · obtain ⟨i, hi⟩ := hram p hm hres
      exact ⟨i.val, 1, by simpa using hi⟩
    have hp₂ : p ≠ 2 := by rintro rfl; exact h₂ hres
    have : Fact p.Prime := ⟨hp⟩
    have hsplit : IsSquare ((4 * K + 1 : ℤ) : ZMod p) := by
      rw [← hfac, Int.cast_natCast]
      apply product_square
      intro q hq
      obtain ⟨hq', hq4⟩ := hqs q hq
      have : Fact q.Prime := ⟨hq'⟩
      exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq4 hp₂).mp
        (by simpa using hres q hq)
    obtain ⟨a, b, c, x, y, ha, hb, hc, hd, he⟩ :=
      small_form hp.pos hn (initial_form hp hp₂ hsplit)
    have hgood : Res qs a := by
      intro q hq
      obtain ⟨hq', hq4⟩ := hqs q hq
      have : Fact q.Prime := ⟨hq'⟩
      let z := formVal a b c x y
      have hz : IsSquare (z : ZMod q) := by
        apply (abs_square_iff z (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))).mp
        rw [show |z| = (p : ℤ) from he]
        exact hres q hq
      have hpq : (p : ZMod q) ≠ 0 := by
        intro h
        exact hm (((Nat.prime_dvd_prime_iff_eq hq' hp).mp
          ((ZMod.natCast_eq_zero_iff ..).mp h)) ▸ hq)
      have hz₀ : (z : ZMod q) ≠ 0 := by
        intro hz₀
        rcases abs_cases z with h | h
        · have H : z = p := h.1.symm.trans he
          exact hpq (by simpa [H] using hz₀)
        · have H : -z = p := h.1.symm.trans he
          have e := congrArg (fun w : ℤ => (w : ZMod q)) H
          exact hpq (by simpa [hz₀] using e.symm)
      exact square_factor (two_ne_zero_mod hq' (by omega))
        (square_identity x y hd (hzero q hq)) hz hz₀
    obtain rfl := reduced_lead_one hd hK ha hb hc hgood check
    have hb' : b = -1 ∨ b = 1 := by
      have hbn : b ≠ 0 := by rintro rfl; simp at hd; omega
      rcases abs_le.mp hb with ⟨_, _⟩
      omega
    rcases hb' with rfl | rfl
    · refine ⟨-x, y, ?_⟩
      have hC : c = -K := by nlinarith
      subst c
      convert he using 2
      dsimp [formVal]
      ring
    · refine ⟨x, y, ?_⟩
      have hC : c = -K := by nlinarith
      subst c
      convert he using 2
      dsimp [formVal]
      ring

set_option maxHeartbeats 2000000 in
-- The finite form certificates enumerate bounded pairs of coefficients.
private theorem norm_criteria {p : ℕ} (hp : p.Prime) :
    (SignedNorm 1 p ↔ Res [5] p) ∧ (SignedNorm 55 p ↔ Res [13, 17] p) ∧
      (SignedNorm 379 p ↔ Res [37, 41] p) ∧ (SignedNorm 1891 p ↔ Res [5, 17, 89] p) := by
  refine ⟨odd_norm_iff _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp, odd_norm_iff _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp,
    odd_norm_iff _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp, odd_norm_iff _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp⟩
  all_goals first
    | decide +kernel
    | simp only [PrincipalCheck, Res, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, IsSquare]
      decide +kernel

private theorem mod_five (p : ℕ) : Res [5] p ↔ p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 4 := by
  have h : ∀ r : ZMod 5, IsSquare r ↔ r.val = 0 ∨ r.val = 1 ∨ r.val = 4 := by
    unfold IsSquare
    decide +kernel
  simpa [Res, ZMod.val_natCast, List.forall_mem_cons] using h (p : ZMod 5)

private theorem odd_class_norm {p : ℕ} (hp : p.Prime) (k : MarkoffIndex) (t K : ℤ)
    (hP : phaseP (startPhase k) = 2 * t + 1)
    (hC : markoffNumber k * markoffC k = t ^ 2 + t - K) :
    classValue k ∈ nLagrangeSpectrum p ↔ SignedNorm K p := by
  rw [classValue_mem_iff_formNorm hp k, hP, hC]
  constructor
  · rintro ⟨u, v, h⟩
    refine ⟨u + t * v, v, ?_⟩
    convert h using 2
    ring
  · rintro ⟨x, y, h⟩
    refine ⟨x - t * y, y, ?_⟩
    convert h using 2
    ring

private theorem silver_class {p : ℕ} (hp : p.Prime) : classValue 1 ∈ nLagrangeSpectrum p ↔
    p % 8 = 1 ∨ p % 8 = 2 ∨ p % 8 = 7 := by
  rw [classValue_mem_iff_formNorm hp 1]
  change (∃ u v : ℤ, |u ^ 2 + 2 * u * v + 1 * (-1) * v ^ 2| = (p : ℤ)) ↔ _
  have hrep := Nat.prime_eq_sq_sub_two_sq_iff hp
  constructor
  · rintro ⟨u, v, h⟩
    let x := u + v
    have he : |x ^ 2 - 2 * v ^ 2| = (p : ℤ) := by
      convert h using 2
      dsimp [x]
      ring
    have hr : ∃ a b : ℤ, a ^ 2 - 2 * b ^ 2 = p := by
      rcases abs_cases (x ^ 2 - 2 * v ^ 2) with hs | hs
      · exact ⟨x, v, hs.1.symm.trans he⟩
      · refine ⟨x + 2 * v, x + v, ?_⟩
        linear_combination he - hs.1
    rcases hrep.mp hr with h | h | h <;> omega
  · intro h
    have hr : p = 2 ∨ p % 8 = 1 ∨ p % 8 = 7 := by
      have := hp.eq_two_or_odd
      omega
    obtain ⟨x, y, hx⟩ := hrep.mpr hr
    refine ⟨x - y, y, ?_⟩
    rw [show (x - y) ^ 2 + 2 * (x - y) * y + 1 * (-1) * y ^ 2 = x ^ 2 - 2 * y ^ 2 by ring,
      hx, abs_of_nonneg (Int.natCast_nonneg _)]

/-- **Congruence conditions for Markoff points in the $p$-Lagrange spectrum.** Let $p$ be a prime
and let $L_p$ be the $p$-Lagrange spectrum. Then: (a) $\sqrt{5} \in L_p$ if and only if
$p \equiv 0, \pm 1 \pmod 5$; (b) $2\sqrt{2} \in L_p$ if and only if $p \equiv 2, \pm 1 \pmod 8$;
(c) $\sqrt{221}/5 \in L_p$ if and only if $p$ is a square modulo $13$ and modulo $17$;
(d) $\sqrt{1517}/13 \in L_p$ if and only if $p$ is a square modulo $37$ and modulo $41$;
(e) $\sqrt{7565}/29 \in L_p$ if and only if $p$ is a square modulo $5$, modulo $17$ and modulo
$89$. Here $p$ is a square modulo $m$ when $p \equiv a^2 \pmod m$ for some integer $a$; this
includes the case $p \equiv 0 \pmod m$.

Part (f) of the source, for $10\sqrt{26}/17$, is omitted: as printed it fails at $p = 17$.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Corollary 27 (`integers-2025-A47-cor-27`). -/
public theorem markoff_points_mem_nLagrangeSpectrum_iff (p : ℕ) (hp : p.Prime) :
    (Real.sqrt 5 ∈ nLagrangeSpectrum p ↔ p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 4) ∧
      (2 * Real.sqrt 2 ∈ nLagrangeSpectrum p ↔ p % 8 = 1 ∨ p % 8 = 2 ∨ p % 8 = 7) ∧
      (Real.sqrt 221 / 5 ∈ nLagrangeSpectrum p ↔
        IsSquare (p : ZMod 13) ∧ IsSquare (p : ZMod 17)) ∧
      (Real.sqrt 1517 / 13 ∈ nLagrangeSpectrum p ↔
        IsSquare (p : ZMod 37) ∧ IsSquare (p : ZMod 41)) ∧
      (Real.sqrt 7565 / 29 ∈ nLagrangeSpectrum p ↔
        IsSquare (p : ZMod 5) ∧ IsSquare (p : ZMod 17) ∧ IsSquare (p : ZMod 89))
    := by
  obtain ⟨h₀, h₂, h₃, h₄⟩ := norm_criteria hp
  have hSilver : classValue 1 = 2 * Real.sqrt 2 := by
    change Real.sqrt (8 : ℤ) / (1 : ℤ) = _
    norm_num only [Int.cast_ofNat, Int.cast_one, div_one]
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num [Real.sqrt_eq_iff_eq_sq]
  refine ⟨?_, hSilver ▸ silver_class hp, ?_, ?_, ?_⟩
  · have h := ((odd_class_norm hp 0 0 1 (by decide) (by decide)).trans h₀).trans (mod_five p)
    change Real.sqrt (5 : ℤ) / (1 : ℤ) ∈ nLagrangeSpectrum p ↔ _ at h
    simpa using h
  · have h := (odd_class_norm hp 2 5 55 (by decide) (by decide)).trans h₂
    change Real.sqrt (221 : ℤ) / (5 : ℤ) ∈ nLagrangeSpectrum p ↔ _ at h
    simpa [Res] using h
  · have h := (odd_class_norm hp 3 14 379 (by decide) (by decide)).trans h₃
    change Real.sqrt (1517 : ℤ) / (13 : ℤ) ∈ nLagrangeSpectrum p ↔ _ at h
    simpa [Res] using h
  · have h := (odd_class_norm hp 4 31 1891 (by decide) (by decide)).trans h₄
    change Real.sqrt (7565 : ℤ) / (29 : ℤ) ∈ nLagrangeSpectrum p ↔ _ at h
    simpa [Res] using h

end MetaMathlibExt
