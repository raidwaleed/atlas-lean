/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.DiagonalThue
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PadeBounds
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PadeArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

open DiagonalPade

private lemma diff_le_pow_diff {l : ℕ} (hl : 0 < l) {v w : ℝ} (hw : 1 ≤ w) (h : w < v) :
    v - w ≤ v ^ l - w ^ l := by
  have hw0 := zero_le_one.trans hw
  calc
    _ ≤ (v - w) * w ^ (l - 1) := le_mul_of_one_le_right (sub_nonneg.mpr h.le) (one_le_pow₀ hw)
    _ = v * w ^ (l - 1) - w ^ l := by rw [sub_mul, ← pow_succ', Nat.sub_add_cancel hl]
    _ ≤ _ := by
      refine sub_le_sub ?_ le_rfl
      have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 h.le (l - 1)) (hw0.trans h.le)
      rwa [← pow_succ', Nat.sub_add_cancel hl] at hmul

private lemma real_gap {l n : ℕ} {t U V A B : ℝ} (hl : 0 < l) (ht : 0 < t) (hu : 0 < U)
    (hv : 0 ≤ V) (he : (t + 1) * U ^ l = t * V ^ l + 1)
    (hi : 8 * (200 * t ^ 2) ^ n < U ^ l)
    (ha : 1 ≤ A) (ha' : A ≤ 5 ^ n) (hab : A ≤ B)
    (hlo : (t⁻¹) ^ (2 * n + 1) / (8 * 200 ^ n) ≤ 1 + t⁻¹ - (B / A) ^ l)
    (hup : 1 + t⁻¹ - (B / A) ^ l ≤ 2 * (t⁻¹) ^ (2 * n + 1)) :
    0 < A * V - B * U ∧ A * V - B * U ≤ 5 ^ n * U * (2 * (t⁻¹) ^ (2 * n + 1)) := by
  have ha0 : 0 < A := zero_lt_one.trans_le ha
  have he' : 1 + t⁻¹ - (V / U) ^ l = 1 / (t * U ^ l) := by
    rw [div_pow]
    field_simp
    linarith
  have hlt : t ^ (2 * n + 1) * (8 * 200 ^ n) < t * U ^ l := by
    rw [pow_succ, pow_mul]
    rw [mul_pow] at hi
    convert mul_lt_mul_of_pos_left hi ht using 1
    ring
  have hcmp : (B / A) ^ l < (V / U) ^ l := by
    have h' : 1 / (t * U ^ l) < (t⁻¹) ^ (2 * n + 1) / (8 * 200 ^ n) := by
      rw [inv_pow, ← one_div, div_div]
      exact one_div_lt_one_div_of_lt (by positivity) hlt
    linarith only [h'.trans_le hlo, he']
  have hBA : 1 ≤ B / A := (one_le_div ha0).mpr hab
  have hgap : B / A < V / U := lt_of_not_ge fun hge =>
    hcmp.not_ge (pow_le_pow_left₀ (div_nonneg hv hu.le) hge _)
  have hdiff : V / U - B / A ≤ 2 * (t⁻¹) ^ (2 * n + 1) := by
    refine (diff_le_pow_diff hl hBA hgap).trans ?_
    have hpos : 0 < 1 / (t * U ^ l) := by positivity
    linarith only [hpos, he', hup]
  rw [show A * V - B * U = A * U * (V / U - B / A) by field_simp]
  exact ⟨mul_pos (mul_pos ha0 hu) (sub_pos.mpr hgap),
    mul_le_mul (mul_le_mul_of_nonneg_right ha' hu.le) hdiff (sub_nonneg.mpr hgap.le)
      (by positivity)⟩

private lemma small_gap {l t U : ℝ} {n : ℕ} (ht : 0 < t)
    (hi : 2 * U * (10 * l) ^ n < t ^ (n + 1)) :
    (2 * l) ^ n * t ^ n * (5 ^ n * U * (2 * (t⁻¹) ^ (2 * n + 1))) < 1 := by
  calc
    _ = 2 * U * (10 * l) ^ n / t ^ (n + 1) := by
      rw [show 10 * l = 2 * l * 5 by ring, mul_pow (2 * l),
        show 2 * n + 1 = n + (n + 1) by omega, pow_add t⁻¹, inv_pow, inv_pow]
      field_simp
    _ < 1 := (div_lt_one (by positivity)).mpr hi

private lemma thue_impossible {l t U V : ℕ} (hl : l.Prime) (hl29 : 29 ≤ l)
    (ht : l ^ 2 ≤ t + 1) (hu : t + 1 ≤ U) (he : (t + 1) * U ^ l = t * V ^ l + 1) : False := by
  obtain ⟨n, hn, hi₁, hi₂⟩ := DiagonalPade.index hl29 ht hu
  have ht4 : 4 ≤ t := by nlinarith
  have ht0 : 0 < t := by omega
  have ht' : (0 : ℝ) < t := by positivity
  have hu' : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl.pos
  let A := (poly n (-(l : ℝ)⁻¹)).eval (t : ℝ)⁻¹
  let B := (poly n (l : ℝ)⁻¹).eval (t : ℝ)⁻¹
  let D := (l : ℝ) ^ scaleExp l n * (t : ℝ) ^ n
  have hz : (t : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht4)
  obtain ⟨ha, ha', hab, hlo, hup⟩ := estimates n hl29 (inv_pos.mpr ht') hz
  have hreal : ((t : ℝ) + 1) * (U : ℝ) ^ l = t * (V : ℝ) ^ l + 1 := by exact_mod_cast he
  have hi : (8 : ℝ) * (200 * (t : ℝ) ^ 2) ^ n < (U : ℝ) ^ l := by exact_mod_cast hi₂
  obtain ⟨hpos, hle⟩ := real_gap hl.pos ht' hu' (Nat.cast_nonneg V) hreal hi ha ha' hab hlo hup
  have hscale : D ≤ (2 * (l : ℝ)) ^ n * t ^ n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast scale_le hl n) (by positivity)
  have hlt : D * (A * V - B * U) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul hscale hle hpos.le (by positivity)) ?_
    exact small_gap ht' (by exact_mod_cast hi₁)
  have h₁ : (n : ℝ) + -(l : ℝ)⁻¹ = ((n * l - 1 : ℕ) : ℝ) / l := by
    rw [Nat.cast_sub (Nat.mul_pos hn hl.pos), Nat.cast_mul, Nat.cast_one, ← sub_eq_add_neg]
    field_simp
  have h₂ : (n : ℝ) + (l : ℝ)⁻¹ = ((n * l + 1 : ℕ) : ℝ) / l := by
    push_cast
    field_simp
  obtain ⟨a, hA⟩ := clear_eval hl ht0 h₁
  obtain ⟨b, hB⟩ := clear_eval hl ht0 h₂
  change D * A = (a : ℝ) at hA
  change D * B = (b : ℝ) at hB
  have hD : 0 < D := by unfold D; positivity
  have hp : 0 < D * (A * V - B * U) := mul_pos hD hpos
  rw [mul_sub, ← mul_assoc D A, ← mul_assoc D B, hA, hB] at hp hlt
  have hp' : 0 < a * V - b * U := by exact_mod_cast hp
  have hlt' : a * V - b * U < 1 := by exact_mod_cast hlt
  omega

public theorem no_diagonal {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (hl : l.Prime) (h : (x ^ n - 1) / (x - 1) = y ^ l) (hm : 29 ≤ n.minFac)
    (hΩ : ArithmeticFunction.cardFactors n ≤ 4) (hd : l ∣ n) : n = l := by
  have hl29 := hm.trans (Nat.minFac_le_of_dvd hl.two_le hd)
  rcases diagonal_thue hx hy hn hl h hm hΩ hd with he | ⟨b, U, V, hb, hu, he⟩
  · exact he
  cases b with
  | zero => have := pow_pos hl.pos 2; omega
  | succ t => exact (thue_impossible hl hl29 hb hu he).elim

end MetaMathlibExt.NagellLjunggrenStructure.Internal
