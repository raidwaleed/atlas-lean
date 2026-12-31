/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SchulzBernoulliOptimum.Internal.NormalComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The error of the normal approximation right of `k / n < 1/3`

The target `err n k p ≤ cE * (1 - 2 * (p * (1 - p)))` holds for `k / n ≤ p < 1` whenever
`0 < k / n < 1/3` or `(n, k) = (3, 1)`.
-/

open Real Set ProbabilityTheory

@[expose] public section

namespace BerryEsseenWanted.SchulzBernoulliOptimum.Internal

/-! ### The error in a window right of `k / n`

The window consists of the points `p = k / n + t / n` with `0 ≤ t ≤ 3/4`. Its bracket is the factor
`(2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ)))` in
`err_window_low`, with `κ = k / n` and `h = 1 / n`. -/

private lemma mass_factor_low {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    exp (1 / (12 * n : ℝ) - 1 / (12 * k + 1) - 1 / (12 * (n - k) + 1)) ≤ 1 - 1 / (12 * k + 2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := Nat.cast_lt.mpr hkn
  have h₁ : 1 / (12 * n : ℝ) ≤ 1 / (12 * (n - k) + 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h₂ : exp (1 / (12 * n : ℝ) - 1 / (12 * k + 1) - 1 / (12 * (n - k) + 1)) ≤
      exp (-(1 / (12 * k + 1))) := exp_le_exp.mpr (by linarith)
  refine h₂.trans ?_
  rw [exp_neg]
  have h₃ := Real.add_one_le_exp (1 / (12 * k + 1 : ℝ))
  have h₄ : (0 : ℝ) < 1 / (12 * k + 1) + 1 := by positivity
  refine (inv_anti₀ h₄ h₃).trans_eq ?_
  field_simp
  ring

/-- For `0 < k < n`, `κ = k / n ≤ 1/3`, `h = 1/n ≤ 1/3`, `p = κ + t/n ≤ 4188/10000` and
`0 ≤ t ≤ 3/4`, the stated polynomial inequality implies the target when the bracket is
nonnegative. -/
private lemma err_window_low {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ t h p : ℝ}
    (hκ : κ = (k : ℝ) / n) (hh : h = 1 / n) (hκ3 : κ ≤ 1 / 3) (hp0 : p ≤ 4188 / 10000)
    (ht : 0 ≤ t) (ht1 : t ≤ 3 / 4) (hh1 : h ≤ 1 / 3) (hp : p = κ + t / n)
    (hbr : 0 ≤ (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ))))
    (hpoly : 0 ≤ 2054 / 1000 * k * (4188 / 10000 - p) ^ 2 -
      ((1 - 2 * κ) * t / (2 * (1 - κ)) - 1 / 14) *
        ((2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ)))) -
      κ * (t / 3 - 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 * h) + κ * t ^ 2 / (2 * (1 - κ)) -
      t ^ 3 / 3 / (2 * (1 - κ))) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (by linarith) hn
  have hh0 : 0 < h := by rw [hh]; positivity
  have hq : 0 < 1 - κ := by linarith
  have hkh : k * h = κ := by rw [hκ, hh]; ring
  have hdiv (x : ℝ) : x / n = x * h := by rw [hh]; ring
  have hp' : p = κ + t * h := by rw [hp, hdiv]
  have hth0 : 0 ≤ t * h := mul_nonneg ht hh0.le
  have hσ1 : 1 / 2 ≤ n * (p * (1 - p)) := by
    have h₁ : 1 ≤ n * p := by
      have : n * κ = k := by rw [hκ]; field_simp
      have h₂ : n * κ ≤ n * p := mul_le_mul_of_nonneg_left (by linarith) hn.le
      linarith only [hk1, this, h₂]
    have := mul_le_mul h₁ (show 1 / 2 ≤ 1 - p by linarith only [hp0]) (by norm_num)
      (by linarith only [h₁])
    linarith only [this]
  have h₁ := err_window hk hkn hκ (by linarith only [hκ3]) (c₀ := (2 - κ) / 3)
    (by linarith [anchor_left hk hkn hκ (by linarith only [hκ3])]) ht ht1 hp hσ1
  have h₂ := (window_mass_le hk hkn hκ (p := p)
    ⟨by linarith only [hκ0, hp', hth0], by linarith only [hp0]⟩).trans
    (mul_le_mul_of_nonneg_right (mass_factor_low hk hkn) (by
      have : 0 ≤ p * (1 - p) / (κ * (1 - κ)) := by
        have : 0 < p := by linarith only [hκ0, hp', hth0]
        have : 0 < 1 - p := by linarith only [hp0]
        positivity
      linarith only [this]))
  have hE0 : 0 ≤ √(2 * π) * √(n * (p * (1 - p))) * bmass n k κ :=
    mul_nonneg (mul_nonneg sqrt_two_pi_pos.le (sqrt_nonneg _))
      (bmass_nonneg ⟨by linarith only [hκ0], by linarith only [hκ3]⟩)
  generalize √(2 * π) * √(n * (p * (1 - p))) * bmass n k κ = E at h₁ h₂ hE0
  -- the bracket
  have hbreq : (2 - κ) / 3 - (t + t ^ 2 / n / (2 * (1 - κ)) - t ^ 3 / n / (6 * (κ * (1 - κ)))) =
      (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ))) := by
    have e₁ : t ^ 3 / n / (6 * (κ * (1 - κ))) = t ^ 3 / (3 * k * (2 * (1 - κ))) := by
      rw [hdiv, ← hkh]
      have : (0 : ℝ) < k := by linarith only [hk1]
      have h3 : 1 - k * h ≠ 0 := by rw [hkh]; exact hq.ne'
      field_simp
      ring
    rw [e₁, hdiv]
    ring
  rw [hbreq] at h₁
  -- the factor
  have hEk : k * (E - 1) ≤ (1 - 2 * κ) * t / (2 * (1 - κ)) - 1 / 14 := by
    have c₁ : p * (1 - p) / (κ * (1 - κ)) = 1 + ((1 - 2 * κ) * (t * h) - (t * h) ^ 2) /
        (κ * (1 - κ)) := by
      rw [hp']; field_simp; ring
    rw [c₁] at h₂
    set w := ((1 - 2 * κ) * (t * h) - (t * h) ^ 2) / (κ * (1 - κ)) with hw
    have hw0 : 0 ≤ w := by
      apply div_nonneg _ (mul_pos hκ0 hq).le
      have : t * h ≤ 3 / 4 * (1 / 3) := mul_le_mul ht1 hh1 hh0.le (by norm_num)
      nlinarith only [hp0, hp', hth0]
    have hkw : k * w ≤ (1 - 2 * κ) * t / (1 - κ) := by
      have : k * w = ((1 - 2 * κ) * t - t ^ 2 * h) / (1 - κ) := by
        rw [hw, ← hkh]
        have : (0 : ℝ) < k := by linarith only [hk1]
        have h3 : 1 - k * h ≠ 0 := by rw [hkh]; exact hq.ne'
        field_simp
      rw [this]
      apply div_le_div_of_nonneg_right _ hq.le
      have : 0 ≤ t ^ 2 * h := by positivity
      linarith only [this]
    have hk2 : 1 / 14 ≤ k * (1 / (12 * k + 2) : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [hk1]
    have h₃ : k * E ≤ k * ((1 - 1 / (12 * k + 2)) * ((1 + (1 + w)) / 2)) :=
      mul_le_mul_of_nonneg_left h₂ (by linarith)
    have h₄ : 0 ≤ k * (1 / (12 * k + 2) : ℝ) * w := by positivity
    have e₁ : (1 - 2 * κ) * t / (2 * (1 - κ)) = (1 - 2 * κ) * t / (1 - κ) / 2 := by field_simp
    rw [e₁]
    linarith only [hkw, hk2, h₃, h₄]
  have hT := target_ge_parabola hp0
  refine h₁.trans (le_trans ?_ hT)
  have hk0 : (0 : ℝ) < k := by linarith only [hk1]
  have hkbr : k * ((2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ)))) =
      k * ((2 - κ) / 3 - t) - κ * t ^ 2 / (2 * (1 - κ)) + t ^ 3 / 3 / (2 * (1 - κ)) := by
    have e₁ : k * (t ^ 2 * h / (2 * (1 - κ))) = κ * t ^ 2 / (2 * (1 - κ)) := by rw [← hkh]; ring
    have e₂ : k * (t ^ 3 / (3 * k * (2 * (1 - κ)))) = t ^ 3 / 3 / (2 * (1 - κ)) := by field_simp
    rw [mul_add, mul_sub, e₁, e₂]
  generalize (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ))) = br
    at hbr hpoly hkbr ⊢
  have h₃ := mul_le_mul_of_nonneg_right hEk hbr
  have e₂ : 2 / 3 * t ^ 3 / n = 2 / 3 * t ^ 3 * h := hdiv _
  have e₃ : 2 / 5 * t ^ 5 / n ^ 2 = 2 / 5 * t ^ 5 * h ^ 2 := by rw [hh]; field_simp
  rw [e₂, e₃]
  have e₄ : k * (2 / 3 * t ^ 3 * h) = 2 / 3 * t ^ 3 * κ := by rw [← hkh]; ring
  have e₅ : k * (2 / 5 * t ^ 5 * h ^ 2) = 2 / 5 * t ^ 5 * h * κ := by rw [← hkh]; ring
  have e₆ : k * ((2 - p) / 3) = k * ((2 - κ) / 3) - κ * t / 3 := by rw [hp', ← hkh]; ring
  refine le_of_mul_le_mul_left ?_ hk0
  rw [mul_add, mul_add, mul_add, mul_sub, e₄, e₅, e₆]
  linarith only [hpoly, hkbr, h₃]

/-- For `0 < κ ≤ 1/3`, `h ≥ 0` and `k ≥ 1`, the bracket is nonincreasing on `0 ≤ t ≤ 3/4`. -/
private lemma bracket_anti {κ h k t₁ t₂ : ℝ} (hκ0 : 0 < κ) (hκ3 : κ ≤ 1 / 3) (hh : 0 ≤ h)
    (hk1 : 1 ≤ k)
    (h₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ 3 / 4) :
    (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) + t₂ ^ 3 / (3 * k * (2 * (1 - κ))) ≤
      (2 - κ) / 3 - t₁ - t₁ ^ 2 * h / (2 * (1 - κ)) + t₁ ^ 3 / (3 * k * (2 * (1 - κ))) := by
  have hq : 0 < 1 - κ := by linarith
  have h₃ : t₁ ^ 2 * h / (2 * (1 - κ)) ≤ t₂ ^ 2 * h / (2 * (1 - κ)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ h₁₂ 2) hh)
      (by linarith)
  have h₄ : t₂ ^ 3 / (3 * k * (2 * (1 - κ))) - t₁ ^ 3 / (3 * k * (2 * (1 - κ))) ≤ t₂ - t₁ := by
    rw [← sub_div, div_le_iff₀ (by positivity)]
    have e : t₂ ^ 3 - t₁ ^ 3 = (t₂ - t₁) * (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h₁₂)
    have h₅ : 4 ≤ 3 * k * (2 * (1 - κ)) := by nlinarith
    nlinarith only [hκ3, hk1, h₁, h₁₂, h₂]
  linarith

/-- The polynomial below is nonnegative when `D = 2 * (1 - κ)`, `E = (1 - 2 * κ) * t - D / 14 * r`,
`B = t / 3 - κ * r`, `0 ≤ t ≤ 3/4 * r` and `κ` is at most `1/5`, `2/7`, `3/10` or `1/3` for `m = 1`,
`2`, `3` or `4`, respectively. -/
private lemma cert_low {m κ t r D E B : ℝ}
    (hm : m = 1 ∧ κ ≤ 1 / 5 ∨ m = 2 ∧ κ ≤ 2 / 7 ∨ m = 3 ∧ κ ≤ 3 / 10 ∨ m = 4 ∧ κ ≤ 1 / 3)
    (ht : 0 ≤ t) (ht1 : t ≤ 3 / 4 * r) (hD : D = 2 * (1 - κ))
    (hE : E = (1 - 2 * κ) * t - D / 14 * r) (hB : B = t / 3 - κ * r) :
    0 ≤ 2054 / 1000 * m * ((4188 / 10000 - κ) * r - t * (κ / m)) ^ 2 * D ^ 2 * r ^ 3 -
      E * ((2 - κ) / 3 * r - t) * D * r ^ 3 - t ^ 2 * (((E + B) / 2) ^ 2 / m) * r -
      κ * (t / 3 * r ^ 4 - 2 / 3 * t ^ 3 * r ^ 2 + 2 / 5 * t ^ 5 * (κ / m)) * D ^ 2 +
      (κ * t ^ 2 * r ^ 3 - t ^ 3 / 3 * r ^ 2) * D := by
  -- `x` and `y` are the distances from `t` to the end points of its half of `[0, 3/4 * r]`; the
  -- factors `r`, equal to `1` in the application, keep the polynomial homogeneous in `x, y`
  obtain ⟨e, x, y, he, hx, hy, rfl, rfl⟩ : ∃ e x y : ℝ, (e = 0 ∨ e = 1) ∧ 0 ≤ x ∧ 0 ≤ y ∧
      t = x + e * (x + y) ∧ r = 8 / 3 * (x + y) := by
    rcases le_total t (3 / 8 * r) with h | h
    · exact ⟨0, t, 3 / 8 * r - t, .inl rfl, ht, by linarith, by ring, by ring⟩
    · exact ⟨1, t - 3 / 8 * r, 3 / 4 * r - t, .inr rfl, by linarith, by linarith, by ring, by ring⟩
  -- `z` is the distance from `κ` to its upper bound; every coefficient in `x, y, z` is nonnegative
  subst hB hE hD
  rcases he with rfl | rfl <;> rcases hm with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    obtain ⟨z, hz, h⟩ := exists_nonneg_add_of_le h <;> obtain rfl := eq_sub_of_add_eq h <;>
    ring_nf <;> positivity

/-- For `k > 0`, `3 * k < n`, `n ≥ 5`, `κ = k / n`, `p = κ + t/n` and `0 ≤ t ≤ 3/4`, the target
holds whenever the bracket is nonnegative. -/
private lemma err_window_low_all {n k : ℕ} (hk : 0 < k) (hkn : 3 * k < n) (hn5 : 5 ≤ n) {κ t p : ℝ}
    (hκ : κ = (k : ℝ) / n) (ht : 0 ≤ t) (ht1 : t ≤ 3 / 4) (hp : p = κ + t / n)
    (hbr : 0 ≤ (2 - κ) / 3 - t - t ^ 2 * (1 / n) / (2 * (1 - κ)) +
      t ^ 3 / (3 * k * (2 * (1 - κ)))) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / n := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh5 : h ≤ 1 / 5 := by
    rw [hh]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn5)
  have hkh : k * h = κ := by rw [hκ, hh]; ring
  have hκ0 : 0 < κ := by rw [← hkh]; positivity
  have hκh : 3 * κ + h ≤ 1 := by
    rw [← hkh, hh]
    field_simp
    exact_mod_cast hkn
  have hκ3 : κ ≤ 1 / 3 := by linarith only [hκh, hh0]
  have hp' : p = κ + t * h := by rw [hp, hh]; ring
  rw [← hh] at hbr
  -- it suffices to treat `m = min k 4` in place of `k`
  obtain ⟨m, hm0, hmk, hm⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ k ∧ (m = 1 ∧ κ ≤ 1 / 5 ∨ m = 2 ∧ κ ≤ 2 / 7 ∨
      m = 3 ∧ κ ≤ 3 / 10 ∨ m = 4 ∧ κ ≤ 1 / 3) := by
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | rfl | hk4
    · exact ⟨1, by simp, by simp, .inl ⟨rfl, by norm_num at hkh; linarith⟩⟩
    · exact ⟨2, by simp, by simp, .inr (.inl ⟨rfl, by norm_num at hkh; linarith⟩)⟩
    · exact ⟨3, by simp, by simp, .inr (.inr (.inl ⟨rfl, by norm_num at hkh; linarith⟩))⟩
    · exact ⟨4, by simp, by exact_mod_cast hk4, .inr (.inr (.inr ⟨rfl, hκ3⟩))⟩
  have hw : h ≤ κ / m :=
    (le_div_iff₀' hm0).2 ((mul_le_mul_of_nonneg_right hmk hh0.le).trans_eq hkh)
  have hδ0 : 0 ≤ 4188 / 10000 - κ - t * (κ / m) := by
    have := mul_le_mul_of_nonneg_right ht1 (div_pos hκ0 hm0).le
    rcases hm with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> linarith only [h', this]
  have hδ1 : 4188 / 10000 - κ - t * (κ / m) ≤ 4188 / 10000 - p := by
    linarith only [hp', mul_le_mul_of_nonneg_left hw ht]
  refine err_window_low hk (by omega) hκ hh hκ3 (by linarith only [hδ0, hδ1]) ht ht1
    (by linarith only [hh5]) hp hbr ?_
  obtain ⟨D, E, B, hD, hE, hB⟩ : ∃ D E B : ℝ, D = 2 * (1 - κ) ∧
      E = (1 - 2 * κ) * t - D / 14 * 1 ∧ B = t / 3 - κ * 1 := ⟨_, _, _, rfl, rfl, rfl⟩
  have hD0 : 0 < D := by linarith only [hD, hκ3]
  have h₁ := mul_le_mul hmk (pow_le_pow_left₀ hδ0 hδ1 2) (sq_nonneg _) hk0.le
  have h₂ : E * B / k ≤ ((E + B) / 2) ^ 2 / m :=
    div_le_div₀ (sq_nonneg _) (by linarith only [sq_nonneg (E - B)]) hm0 hmk
  -- the polynomial of `err_window_low`, multiplied by `D ^ 2`
  have key : 0 ≤ 2054 / 1000 * D ^ 2 * (k * (4188 / 10000 - p) ^ 2) -
      E * ((2 - κ) / 3 - t) * D - t ^ 2 * (E * B / k) -
      κ * (t / 3 - 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5 * h) * D ^ 2 + (κ * t ^ 2 - t ^ 3 / 3) * D := by
    linarith only [cert_low hm ht (by linarith) hD hE hB,
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg D), mul_le_mul_of_nonneg_left h₂ (sq_nonneg t),
      mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ κ * t ^ 5 * D ^ 2)]
  refine (mul_nonneg_iff_of_pos_left (pow_pos hD0 2)).1 (key.trans_eq ?_)
  rw [← hD, hE, hB, ← hkh]
  field_simp
  ring

/-! ### The error beyond the window -/

/-- A lower bound for the gain in the Taylor estimate when `n > 0`, `5/4 ≤ w ≤ n/4`, `A ≥ 1/2`,
`z ≥ 0` and `z + A ≤ 1`. -/
private lemma window_gain {n w A z : ℝ} (hn : 0 < n) (hw : 5 / 4 ≤ w) (hw4 : w ≤ n / 4)
    (hA : 1 / 2 ≤ A)
    (hz : 0 ≤ z) (hzA : z + A ≤ 1) :
    4 / n * ((1 / 8 + 3 / 4 * z + 3 / 2 * z ^ 2) / 6 - (1 / 2 + z) ^ 5 / 50) ≤
      (A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / (6 * w) - (z + A) ^ 5 / (40 * w ^ 2) := by
  have hw0 : 0 < w := by linarith
  -- monotonicity in `A`
  have h₁ : (1 / 8 + 3 / 4 * z + 3 / 2 * z ^ 2) / 6 - (1 / 2 + z) ^ 5 / 50 ≤
      (A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / 6 - (z + A) ^ 5 / 50 := by
    have key (x y u : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
        0 ≤ 25 * ((x + y) ^ 3 - x ^ 3) * (x + y + u) ^ 2 - 3 * ((x + y) ^ 5 - x ^ 5) := by
      ring_nf
      positivity
    linarith only [key (1 / 2 + z) (A - 1 / 2) (1 - z - A) (by linarith) (by linarith)
      (by linarith)]
  have h₂ : 0 ≤ (1 / 8 + 3 / 4 * z + 3 / 2 * z ^ 2) / 6 - (1 / 2 + z) ^ 5 / 50 := by
    have hz1 : z ≤ 1 / 2 := by linarith
    have p₁ : (1 / 2 + z) ^ 5 ≤ (1 / 2 + z) ^ 3 :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by norm_num)
    linarith only [mul_nonneg hz hz, mul_nonneg (mul_nonneg hz hz) (sub_nonneg.mpr hz1), hz, p₁]
  have h₃ : (z + A) ^ 5 / (40 * w ^ 2) ≤ (z + A) ^ 5 / (50 * w) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith only [hw]
  have h₄ : (A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / (6 * w) - (z + A) ^ 5 / (50 * w) =
      1 / w * ((A ^ 3 + 3 * A ^ 2 * z + 3 * A * z ^ 2) / 6 - (z + A) ^ 5 / 50) := by
    field_simp
  have h₅ : 4 / n ≤ 1 / w := by
    rw [div_le_div_iff₀ hn hw0]; linarith only [hw4]
  have h₆ := mul_le_mul h₅ h₁ h₂ (by positivity)
  linarith only [h₃, h₄, h₆]

/-- For `n ≥ 8`, `1/5 ≤ κ = k / n < 1/3`, `1/2 ≤ t ≤ (2 - κ)/3` and `K = κ + t/n`, the target holds
for `K < p < 1` if the lower tail at `K` is at most one half and the nonnegative shift
`μ = (n + 1/3) * K - k - 2/3` satisfies `n * μ ≤ (2 - κ)/9 - 3/4 * (κ - 1/5)`. -/
private lemma err_right_low_mid {n k : ℕ} (hkn : 3 * k < n) (hn8 : 8 ≤ n) {κ t K μ : ℝ}
    (hκ : κ = (k : ℝ) / n) (hκ5 : 1 / 5 ≤ κ) (hK : K = κ + t / n) (ht : 1 / 2 ≤ t)
    (ht1 : t ≤ (2 - κ) / 3) (hKμ : (n + 1 / 3) * K = k + 2 / 3 + μ) (hμ : 0 ≤ μ)
    (hμ1 : n * μ ≤ (2 - κ) / 9 - 3 / 4 * (κ - 1 / 5))
    (hF : 1 - binomTail n (k + 1) K ≤ 1 / 2) {p : ℝ} (hp : p ∈ Ioo K 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn : (0 : ℝ) < n := by linarith
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hkn' : 3 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk2 : (2 : ℝ) ≤ k := by
    have h₁ : 1 / 5 * (8 : ℝ) ≤ k := by rw [hk']; nlinarith only [hκ5, hn8']
    have h₂ : 1 < k := by
      have : (1 : ℝ) < k := by linarith
      exact_mod_cast this
    exact_mod_cast h₂
  have hκ3 : κ ≤ 1 / 3 := by nlinarith only [hk', hkn']
  have hnt : n * (t / n) = t := by field_simp
  have hnK : n * K = k + t := by rw [hK, mul_add, hnt, hk']
  have hμ2 : μ ≤ 1 / 40 := by nlinarith only [hκ5, hμ1, hn8']
  have hK1 : K ≤ 37 / 100 := by
    by_contra hcon
    have := mul_lt_mul_of_pos_left (not_le.mp hcon) hn
    rw [hnK] at this
    have h₁ : 3 * (n * κ) + 1 ≤ n := by rw [← hk']; exact hkn'
    linarith
  have hK0 : 0 < K := by rw [hK]; have : 0 < t / n := by positivity
                         linarith only [hκ5, hK, ht1, hKμ, hμ, hnK]
  rcases le_total (1 / 2) p with h | h
  · exact err_right_ge_half (by omega) (by omega) hK0 hK1 hKμ hμ (by linarith) hF ⟨h, hp.2⟩
  have hp0 : 0 < p := hK0.trans hp.1
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp.2)
  have hv4 : p * (1 - p) ≤ 1 / 4 := by linarith only [sq_nonneg (p - 1 / 2)]
  have h₁ := err_right_le (by omega : k < n) ⟨hK0, by linarith⟩ hKμ hμ hF hp
  rw [max_eq_left (by linarith), zero_div, add_zero] at h₁
  have hw : 5 / 4 ≤ n * (p * (1 - p)) := by
    have h₂ : 5 / 2 ≤ n * p := by
      have := mul_le_mul_of_nonneg_left hp.1.le hn.le
      rw [hnK] at this
      linarith only [ht, hk2, this]
    have := mul_le_mul h₂ (show 1 / 2 ≤ 1 - p by linarith only [h]) (by norm_num)
      (by linarith only [h₂])
    linarith only [this]
  have hw4 : n * (p * (1 - p)) ≤ n / 4 := by
    have := mul_le_mul_of_nonneg_left hv4 hn.le
    linarith only [this]
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ((n : ℝ) + 1 / 3) * (p - K) := ⟨_, rfl⟩
  have hζ0 : 0 ≤ ζ := by rw [hζ]; exact mul_nonneg (by linarith) (by linarith only [hp.1])
  obtain ⟨A, hA⟩ : ∃ A, A = (2 - p) / 3 + μ := ⟨_, rfl⟩
  rw [← hζ, ← hA] at h₁
  have hA2 : 1 / 2 ≤ A := by linarith only [hμ, h, hA]
  have hκp : κ ≤ p := by
    have : 0 < t / n := by positivity
    linarith only [hp.1, ht1, hKμ, hμ, hnK]
  have hA3 : A ≤ 5 / 8 := by linarith only [hκ5, hμ2, hA, hκp]
  have bound (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1 / 4) (hzζ : z ≤ ζ) :
      err n k p ≤ A + z / (6 * n) -
        4 / n * ((1 / 8 + 3 / 4 * z + 3 / 2 * z ^ 2) / 6 - (1 / 2 + z) ^ 5 / 50) := by
    have h₂ := window_le_poly (n := n) (by omega) hv hv4
      (by linarith only [hμ, h, hA] : 1 / 3 ≤ A) hz hzζ
    have h₃ := window_gain hn hw hw4 hA2 hz (by linarith only [hμ2, hp0, hA, hz1])
    linarith only [h₁, h₂, h₃]
  have hT := target_ge p
  rcases le_total (1 / 4) ζ with h' | h'
  · -- far from `K`
    have h₂ := bound (1 / 4) (by norm_num) le_rfl h'
    have h₃ : 1 / 4 / (6 * n) - 4 / n * ((1 / 8 + 3 / 4 * (1 / 4) + 3 / 2 * (1 / 4) ^ 2) / 6 -
        (1 / 2 + 1 / 4) ^ 5 / 50) ≤ -(1 / 5 / (n : ℝ)) := by
      have e : 1 / 4 / (6 * n) - 4 / n * ((1 / 8 + 3 / 4 * (1 / 4) + 3 / 2 * (1 / 4) ^ 2) / 6 -
        (1 / 2 + 1 / 4) ^ 5 / 50) + 1 / 5 / (n : ℝ) = (1 / 24 - 4 * ((1 / 8 + 3 / 4 * (1 / 4) +
          3 / 2 * (1 / 4) ^ 2) / 6 - (1 / 2 + 1 / 4) ^ 5 / 50) + 1 / 5) / n := by
        field_simp
        ring
      have : (1 / 24 - 4 * ((1 / 8 + 3 / 4 * (1 / 4) +
          3 / 2 * (1 / 4) ^ 2) / 6 - (1 / 2 + 1 / 4) ^ 5 / 50) + 1 / 5) / (n : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) hn.le
      linarith only [e, this]
    have h₄ : μ ≤ 1 / 5 / n := by
      rw [le_div_iff₀ hn]
      linarith only [hκ5, hμ1]
    linarith only [hA, hT, h₂, h₃, h₄]
  · -- close to `K`
    have h₂ := bound ζ hζ0 h' le_rfl
    have hpeq : n * p ≤ k + t + ζ := by
      have : n * (p - K) ≤ ζ := by
        rw [hζ]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith only [hp.1])
      linarith only [hnK, this]
    have hp4 : p ≤ 4188 / 10000 := by
      by_contra hcon
      have := mul_lt_mul_of_pos_left (not_le.mp hcon) hn
      linarith only [hKμ, hn8', hkn', hμ2, hp0, hζ, h', this]
    have hT' := target_ge_parabola hp4
    -- the polynomial in `ζ`
    have h₃ : 101 / 1250 + 3 / 10 * ζ ≤ 4 * ((1 / 8 + 3 / 4 * ζ + 3 / 2 * ζ ^ 2) / 6 -
        (1 / 2 + ζ) ^ 5 / 50) - ζ / 6 := by
      have b (i j : ℕ) : 0 ≤ ζ ^ i * (1 / 4 - ζ) ^ j :=
        mul_nonneg (pow_nonneg hζ0 i) (pow_nonneg (sub_nonneg.mpr h') j)
      linarith only [b 5 0, b 4 1, b 3 2, b 2 3, b 1 4, b 0 5]
    -- the parabola
    have h₄ : 2054 / 1000 * (2 * (73 / 1000) * (4188 / 10000 * n - (k + t + ζ)) -
        (73 / 1000) ^ 2 * n) ≤ n * (2054 / 1000 * (4188 / 10000 - p) ^ 2) := by
      have := mul_nonneg hn.le (sq_nonneg (4188 / 10000 - p - 73 / 1000))
      linarith only [hpeq, this]
    have h₅ : n * μ ≤ 101 / 1250 + 3 / 10 * ζ + 2054 / 1000 *
        (2 * (73 / 1000) * (4188 / 10000 * n - (k + t + ζ)) - (73 / 1000) ^ 2 * n) := by
      have hκlow : 1 / 3 - (n - 3 * k) / 24 ≤ κ := by
        have h₆ : κ = 1 / 3 - (n - 3 * k) / (3 * n) := by rw [hk']; field_simp; ring
        have h₇ : (n - 3 * k) / (3 * n) ≤ (n - 3 * k) / (24 : ℝ) :=
          div_le_div_of_nonneg_left (by linarith only [hkn']) (by norm_num)
            (by linarith only [hn8'])
        linarith only [h₆, h₇]
      linarith only [ht1, hμ1, hn8', hkn', hζ0, hκlow]
    have h₆ : n * err n k p ≤ n * (cE * (1 - 2 * (p * (1 - p)))) := by
      have h₇ := mul_le_mul_of_nonneg_left h₂ hn.le
      have h₈ := mul_le_mul_of_nonneg_left hT' hn.le
      have e : n * (A + ζ / (6 * n) - 4 / n * ((1 / 8 + 3 / 4 * ζ + 3 / 2 * ζ ^ 2) / 6 -
          (1 / 2 + ζ) ^ 5 / 50)) = n * A + ζ / 6 - 4 * ((1 / 8 + 3 / 4 * ζ + 3 / 2 * ζ ^ 2) / 6 -
          (1 / 2 + ζ) ^ 5 / 50) := by
        field_simp
      rw [e, hA] at h₇
      linarith only [h₃, h₄, h₅, h₇, h₈]
    exact le_of_mul_le_mul_left h₆ hn

/-- If `κ ≤ 1/3`, `t₂ ≥ 0` and the bracket at `t₂` is nonpositive, the bracket has a zero in
`(0, t₂]`. -/
private lemma bracket_zero {κ h k t₂ : ℝ} (hκ3 : κ ≤ 1 / 3) (ht₂ : 0 ≤ t₂)
    (h₂ : (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) + t₂ ^ 3 / (3 * k * (2 * (1 - κ))) ≤ 0) :
    ∃ t ∈ Ioc 0 t₂,
      (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ))) = 0 := by
  have hq : 0 < 1 - κ := by linarith
  have hc : ContinuousOn (fun t : ℝ ↦ (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) +
      t ^ 3 / (3 * k * (2 * (1 - κ)))) (Icc 0 t₂) := by fun_prop
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' ht₂ hc (show (0 : ℝ) ∈ _ from ⟨h₂, by
    norm_num; linarith⟩)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, h0⟩
  rintro rfl
  norm_num at h0
  linarith

/-- For `n ≥ 8` and `0 < κ = k / n < 1/3`, a bracket zero `0 < t ≤ 3/4` and the stated conditional
target bound beyond `K = κ + t/n` imply the target throughout `κ ≤ p < 1`. -/
private lemma err_right_of_zero {n k : ℕ} (hk : 0 < k) (hkn : 3 * k < n) (hn8 : 8 ≤ n) {κ t p : ℝ}
    (hκ : κ = (k : ℝ) / n) (ht : 0 < t) (ht1 : t ≤ 3 / 4)
    (h0 : (2 - κ) / 3 - t - t ^ 2 * (1 / n) / (2 * (1 - κ)) +
      t ^ 3 / (3 * k * (2 * (1 - κ))) = 0)
    (hright : ∀ K μ : ℝ, K = κ + t / n → μ = t * (1 + 1 / n / 3) - (2 - κ) / 3 →
      (n + 1 / 3) * K = k + 2 / 3 + μ → 0 ≤ μ → 1 - binomTail n (k + 1) K ≤ 1 / 2 →
      ∀ p ∈ Ioo K 1, err n k p ≤ cE * (1 - 2 * (p * (1 - p))))
    (hp : p ∈ Ico κ 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn : (0 : ℝ) < n := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : 3 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (by linarith) hn
  have hκ3 : κ ≤ 1 / 3 := by nlinarith only [hkn', hk']
  have hq : 0 < 1 - κ := by linarith
  have hnp : n * (p - κ) / n = p - κ := by field_simp
  rcases le_total (n * (p - κ)) t with h | h
  · refine err_window_low_all hk hkn (by omega) hκ (t := n * (p - κ))
      (mul_nonneg hn.le (sub_nonneg.mpr hp.1)) (h.trans ht1) (by rw [hnp]; ring) ?_
    rw [← h0]
    exact bracket_anti hκ0 hκ3 (by positivity) hk1 (mul_nonneg hn.le (sub_nonneg.mpr hp.1)) h ht1
  · have hK : κ + t / n ≤ p := by
      have := div_le_div_of_nonneg_right h hn.le
      rw [hnp] at this
      linarith
    rcases hK.eq_or_lt with h' | h'
    · exact err_window_low_all hk hkn (by omega) hκ ht.le ht1 h'.symm h0.ge
    · have e₁ : t ^ 3 / n / (6 * (κ * (1 - κ))) = t ^ 3 / (3 * k * (2 * (1 - κ))) := by
        rw [hk']; field_simp; ring
      have hF : 1 - binomTail n (k + 1) (κ + t / n) ≤ 1 / 2 := by
        refine window_end hk (by omega) hκ (by linarith) (c₀ := (2 - κ) / 3)
          (by linarith only [anchor_left hk (by omega : k < n) hκ (by linarith)]) ht.le ht1 ?_
        rw [e₁]
        have e₂ : t ^ 2 / n / (2 * (1 - κ)) = t ^ 2 * (1 / n) / (2 * (1 - κ)) := by ring
        rw [e₂]
        linarith
      have hμ0 : 0 ≤ t * (1 + 1 / n / 3) - (2 - κ) / 3 := by
        have e₂ : t * (1 + 1 / n / 3) - (2 - κ) / 3 =
            t / (3 * k * (2 * (1 - κ))) * ((t - 3 / 2 * κ) ^ 2 + κ * (2 - 17 / 4 * κ)) := by
          have e₃ : (2 - κ) / 3 = t + t ^ 2 * (1 / n) / (2 * (1 - κ)) -
              t ^ 3 / (3 * k * (2 * (1 - κ))) := by linarith only [h0]
          rw [e₃, hk']
          field_simp
          ring
        rw [e₂]
        have : 0 ≤ κ * (2 - 17 / 4 * κ) := mul_nonneg hκ0.le (by linarith)
        positivity
      refine hright _ _ rfl rfl ?_ hμ0 hF p ⟨h', hp.2⟩
      rw [hk']
      field_simp
      ring

/-- The target holds for `n ≥ 8`, `0 < κ = k / n < 1/5` and `κ ≤ p < 1`. -/
private lemma err_right_low_a {n k : ℕ} (hk : 0 < k) (hkn : 3 * k < n) (hn8 : 8 ≤ n)
    (h5 : 5 * k < n) {κ p : ℝ}
    (hκ : κ = (k : ℝ) / n) (hp : p ∈ Ico κ 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn : (0 : ℝ) < n := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : 3 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (by linarith) hn
  have hκ3 : κ ≤ 1 / 3 := by nlinarith
  have hq : 0 < 1 - κ := by linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / n := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh8 : h ≤ 1 / 8 := by rw [hh]; exact one_div_le_one_div_of_le (by norm_num) hn8'
  have hkh : k * h = κ := by rw [hκ, hh]; ring
  have hD : 0 < 2 * (1 - κ) := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hnh : n * h = 1 := by rw [hh]; field_simp
  -- `κ < 1/5`
  have hκ5 : κ < 1 / 5 := by
    have : 5 * (k : ℝ) < n := by exact_mod_cast h5
    rw [hκ, div_lt_div_iff₀ hn (by norm_num)]
    linarith
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ℝ, t₂ = (2 - κ) / 3 + (1 - 5 * κ) / (15 * k) := ⟨_, rfl⟩
  have he0 : 0 ≤ (1 - 5 * κ) / (15 * k) := div_nonneg (by linarith) (by linarith)
  have he1 : (1 - 5 * κ) / (15 * k) ≤ (1 - 5 * κ) / 15 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hbr : (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) +
      t₂ ^ 3 / (3 * k * (2 * (1 - κ))) ≤ 0 := by
    have e₁ : (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) + t₂ ^ 3 / (3 * k * (2 * (1 - κ))) =
        (1 - 5 * κ) / (3 * k * (2 * (1 - κ))) *
          (t₂ ^ 2 * (2 / 3 + 1 / (15 * k)) - 2 / 5 * (1 - κ)) := by
      have e₂ : t₂ - 3 * κ = (1 - 5 * κ) * (2 / 3 + 1 / (15 * k)) := by rw [ht₂]; ring
      have e₃ : t₂ ^ 2 * h / (2 * (1 - κ)) = t₂ ^ 2 * (3 * κ) / (3 * k * (2 * (1 - κ))) := by
        rw [← hkh]
        have : 1 - k * h ≠ 0 := by rw [hkh]; exact hq.ne'
        field_simp
      have e₄ : (2 - κ) / 3 - t₂ =
          -((1 - 5 * κ) * (2 / 5 * (1 - κ)) / (3 * k * (2 * (1 - κ)))) := by
        rw [ht₂]; field_simp; ring
      rw [e₃, e₄, div_mul_eq_mul_div, ← sub_eq_zero]
      have e₅ : t₂ ^ 3 = t₂ ^ 2 * (3 * κ) + t₂ ^ 2 * (t₂ - 3 * κ) := by ring
      rw [e₅, e₂]
      ring
    rw [e₁]
    apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by positivity))
    have h₁ : t₂ ≤ 11 / 15 - 2 / 3 * κ := by rw [ht₂]; linarith
    have h₂ : 0 ≤ t₂ := by rw [ht₂]; linarith only [hκ3, he0]
    have h₃ : 1 / (15 * k : ℝ) ≤ 1 / 15 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h₄ := mul_le_mul (pow_le_pow_left₀ h₂ h₁ 2)
      (show 2 / 3 + 1 / (15 * k : ℝ) ≤ 11 / 15 by linarith only [h₃]) (by positivity) (sq_nonneg _)
    nlinarith only [hκ0, ht₂, he0, he1, h₃]
  obtain ⟨t, ht, h0⟩ := bracket_zero hκ3 (by linarith) hbr
  have ht₂3 : t₂ ≤ 3 / 4 := by rw [ht₂]; linarith
  refine err_right_of_zero hk hkn hn8 hκ ht.1 (ht.2.trans ht₂3) (by rw [← hh]; exact h0) ?_ hp
  intro K μ hK hμ hKμ hμ0 hF p hp
  rw [← hh] at hμ
  have hKle : K ≤ κ + t₂ * h := by
    have e : t / n = t * h := by rw [hh]; ring
    rw [hK, e]
    have := mul_le_mul_of_nonneg_right ht.2 hh0.le
    linarith only [this]
  have hμle : μ ≤ t₂ * (1 + h / 3) - (2 - κ) / 3 := by
    rw [hμ]
    have := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ 1 + h / 3 by linarith only [hh0])
    linarith only [this]
  have hK0 : 0 < K := by rw [hK]; have := div_pos ht.1 hn; linarith only [hκ0, this]
  -- the two cases
  have main (a b : ℝ) (hKa : K ≤ a) (hμb : μ ≤ b) (ha : a ≤ 27 / 100) (hb : b ≤ 7 / 100)
      (hab : b ≤ 8 / 5 * (4188 / 10000 - a) ^ 2 - 39 / 1000 * (4188 / 10000 - a) - 1 / 1000) :
      err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
    refine err_right_quad (by omega) (by omega) hK0 (hKa.trans ha) hKμ hμ0 (hμb.trans hb) hF ?_ hp
    have : 0 ≤ (a - K) * (8 / 5 * (4188 / 10000 - K + (4188 / 10000 - a)) - 39 / 1000) :=
      mul_nonneg (by linarith only [hKa]) (by linarith only [hKa, ha])
    linarith only [hμb, hab, this]
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · have hκe : h = κ := by rw [← hkh]; push_cast; ring
    rw [hκe] at hKle hμle hh8
    have ht₂' : t₂ = 11 / 15 - 2 / 3 * κ := by rw [ht₂]; push_cast; ring
    rw [ht₂'] at hKle hμle
    refine main (26 / 15 * κ) (1 / 15 - 4 / 45 * κ) (by linarith only [sq_nonneg κ, hKle])
      (by linarith only [sq_nonneg κ, hμle]) (by linarith only [hh8]) (by linarith only [hκ0]) ?_
    linarith only [sq_nonneg (1 / 8 - κ), hh8]
  · have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hhκ : h ≤ κ / 2 := by
      have := mul_le_mul_of_nonneg_right hk2' hh0.le
      linarith only [hkh, this]
    have ht₂' : t₂ ≤ 7 / 10 - κ / 2 := by
      have : (1 - 5 * κ) / (15 * k) ≤ (1 - 5 * κ) / 30 :=
        div_le_div_of_nonneg_left (by linarith only [hκ5]) (by norm_num) (by linarith only [hk2'])
      rw [ht₂]
      linarith only [this]
    have h₁ : t₂ * h ≤ (7 / 10 - κ / 2) * (κ / 2) :=
      mul_le_mul ht₂' hhκ hh0.le (by linarith only [hκ3])
    refine main (27 / 20 * κ) (1 / 30 - κ / 20) (by linarith only [sq_nonneg κ, hKle, h₁])
      (by linarith only [sq_nonneg κ, hμle, ht₂', h₁]) (by linarith only [hκ5])
      (by linarith only [hκ0]) ?_
    linarith only [sq_nonneg (1 / 5 - κ), hκ5]

/-- For `1/5 ≤ κ ≤ 1/3`, `k > 0`, `0 < h ≤ 1/8` and `k * h = κ`, the bracket is nonpositive at
`t₂ = (2 - κ)/3 - 3/4 * (κ - 1/5) * h`. -/
private lemma bracket_nonpos {κ h k t₂ : ℝ} (hκ5 : 1 / 5 ≤ κ) (hκ3 : κ ≤ 1 / 3) (hk0 : 0 < k)
    (hh0 : 0 < h) (hh8 : h ≤ 1 / 8) (hkh : k * h = κ)
    (ht₂ : t₂ = (2 - κ) / 3 - 3 / 4 * (κ - 1 / 5) * h) :
    (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) + t₂ ^ 3 / (3 * k * (2 * (1 - κ))) ≤ 0 := by
  have hq : 0 < 1 - κ := by linarith
  have hc1 : 3 / 4 * (κ - 1 / 5) * h ≤ 1 / 10 * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
  have e₁ : (2 - κ) / 3 - t₂ - t₂ ^ 2 * h / (2 * (1 - κ)) + t₂ ^ 3 / (3 * k * (2 * (1 - κ))) =
      (κ - 1 / 5) / (3 * k * (2 * (1 - κ))) *
        (9 / 2 * (κ * (1 - κ)) - t₂ ^ 2 * (10 / 3 + 3 / 4 * h)) := by
    have e₂ : 3 * κ - t₂ = (κ - 1 / 5) * (10 / 3 + 3 / 4 * h) := by rw [ht₂]; ring
    have e₃ : t₂ ^ 2 * h / (2 * (1 - κ)) = t₂ ^ 2 * (3 * κ) / (3 * k * (2 * (1 - κ))) := by
      rw [← hkh]
      have : 1 - k * h ≠ 0 := by rw [hkh]; exact hq.ne'
      field_simp
    have e₄ : (2 - κ) / 3 - t₂ = (κ - 1 / 5) * (9 / 2 * (κ * (1 - κ))) /
        (3 * k * (2 * (1 - κ))) := by
      rw [ht₂]
      have : 3 / 4 * (κ - 1 / 5) * h = 3 / 4 * (κ - 1 / 5) * (κ / k) := by
        rw [← hkh]; field_simp
      rw [this]
      field_simp
      ring
    rw [e₃, e₄, div_mul_eq_mul_div, ← sub_eq_zero]
    have e₅ : t₂ ^ 3 = t₂ ^ 2 * (3 * κ) - t₂ ^ 2 * (3 * κ - t₂) := by ring
    rw [e₅, e₂]
    ring
  rw [e₁]
  apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by positivity))
  have h₁ : (2 - κ) / 3 - 1 / 10 * h ≤ t₂ := by rw [ht₂]; linarith only [hc1]
  have h₂ := pow_le_pow_left₀ (show 0 ≤ (2 - κ) / 3 - 1 / 10 * h by linarith) h₁ 2
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 10 / 3 + 3 / 4 * h by linarith only [hh0])
  nlinarith only [mul_nonneg hh0.le (sub_nonneg.mpr hh8), mul_nonneg hh0.le (sub_nonneg.mpr hκ3),
    hκ3, hh8, ht₂]

/-- For `κ ≥ 1/5`, `h > 0` and `t ≤ (2 - κ)/3 - 3/4 * (κ - 1/5) * h`, an upper bound for the shift
`t * (1 + h/3) - (2 - κ)/3`. -/
private lemma shift_le {κ h t t₂ : ℝ} (hκ5 : 1 / 5 ≤ κ) (hh0 : 0 < h) (ht : t ≤ t₂)
    (ht₂ : t₂ = (2 - κ) / 3 - 3 / 4 * (κ - 1 / 5) * h) :
    t * (1 + h / 3) - (2 - κ) / 3 ≤ h * ((2 - κ) / 9 - 3 / 4 * (κ - 1 / 5)) := by
  have hc0 : 0 ≤ (κ - 1 / 5) * h ^ 2 := mul_nonneg (by linarith) (sq_nonneg h)
  have h₁ := mul_le_mul_of_nonneg_right ht (show 0 ≤ 1 + h / 3 by linarith)
  rw [ht₂] at h₁
  linarith

/-- For `κ ≤ 1/3`, `k > 0` and `0 < h ≤ 1/8`, every bracket zero `0 < t ≤ 3/5` satisfies
`1/2 ≤ t`. -/
private lemma half_le_zero {κ h k t : ℝ} (hκ3 : κ ≤ 1 / 3) (hk0 : 0 < k)
    (hh0 : 0 < h) (hh8 : h ≤ 1 / 8) (ht : 0 < t) (ht1 : t ≤ 3 / 5)
    (h0 : (2 - κ) / 3 - t - t ^ 2 * h / (2 * (1 - κ)) + t ^ 3 / (3 * k * (2 * (1 - κ))) = 0) :
    1 / 2 ≤ t := by
  have hq : 0 < 1 - κ := by linarith
  have h₁ : t ^ 2 * h / (2 * (1 - κ)) ≤ 9 / 25 * (1 / 8) / (4 / 3) := by
    apply div_le_div₀ (by norm_num) _ (by norm_num) (by linarith)
    exact mul_le_mul (by nlinarith) hh8 hh0.le (by norm_num)
  have h₂ : 0 ≤ t ^ 3 / (3 * k * (2 * (1 - κ))) := by positivity
  linarith

/-- The target holds for `n ≥ 8`, `1/5 ≤ κ = k / n < 1/3` and `κ ≤ p < 1`. -/
private lemma err_right_low_b {n k : ℕ} (hk : 0 < k) (hkn : 3 * k < n) (hn8 : 8 ≤ n)
    (h5 : n ≤ 5 * k) {κ p : ℝ}
    (hκ : κ = (k : ℝ) / n) (hp : p ∈ Ico κ 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn : (0 : ℝ) < n := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : 3 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (by linarith) hn
  have hκ3 : κ ≤ 1 / 3 := by nlinarith
  have hq : 0 < 1 - κ := by linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / n := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh8 : h ≤ 1 / 8 := by rw [hh]; exact one_div_le_one_div_of_le (by norm_num) hn8'
  have hkh : k * h = κ := by rw [hκ, hh]; ring
  have hD : 0 < 2 * (1 - κ) := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hnh : n * h = 1 := by rw [hh]; field_simp
  -- `1/5 ≤ κ`
  have hκ5 : 1 / 5 ≤ κ := by
    have : (n : ℝ) ≤ 5 * k := by exact_mod_cast h5
    rw [hκ, div_le_div_iff₀ (by norm_num) hn]
    linarith
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ℝ, t₂ = (2 - κ) / 3 - 3 / 4 * (κ - 1 / 5) * h := ⟨_, rfl⟩
  have hc0 : 0 ≤ 3 / 4 * (κ - 1 / 5) * h := by
    have : 0 ≤ κ - 1 / 5 := by linarith
    positivity
  have hc1 : 3 / 4 * (κ - 1 / 5) * h ≤ 1 / 10 * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
  have hbr := bracket_nonpos hκ5 hκ3 hk0 hh0 hh8 hkh ht₂
  have ht₂0 : 0 ≤ t₂ := by rw [ht₂]; linarith only [hκ3, hh8, hc1]
  obtain ⟨t, ht, h0⟩ := bracket_zero hκ3 ht₂0 hbr
  have ht₂3 : t₂ ≤ (2 - κ) / 3 := by rw [ht₂]; linarith only [hc0]
  refine err_right_of_zero hk hkn hn8 hκ ht.1 (by linarith only [ht.2, hκ0, ht₂, hc0])
    (by rw [← hh]; exact h0) ?_ hp
  intro K μ hK hμ hKμ hμ0 hF p hp
  rw [← hh] at hμ
  refine err_right_low_mid hkn hn8 hκ hκ5 hK
    (half_le_zero hκ3 hk0 hh0 hh8 ht.1 (by linarith only [ht.2, hκ5, ht₂, hc0]) h0)
    (ht.2.trans ht₂3) hKμ hμ0 ?_ hF hp
  have h₁ := shift_le hκ5 hh0 ht.2 ht₂
  rw [← hμ] at h₁
  calc n * μ ≤ n * (h * ((2 - κ) / 9 - 3 / 4 * (κ - 1 / 5))) :=
        mul_le_mul_of_nonneg_left h₁ hn.le
    _ = n * h * ((2 - κ) / 9 - 3 / 4 * (κ - 1 / 5)) := by ring
    _ = _ := by rw [hnh, one_mul]

/-! ### Small numbers of trials -/

/-- For `n ≥ 3`, `s₀ > 0`, `1/n ≤ p ≤ 1/2`, `n * p - 1 ≤ 3/4` and `n * p * (1 - p) ≥ 1/2`, the two
stated inequalities imply the target at `k = 1`. -/
private lemma err_window_pair {n : ℕ} (hn : 3 ≤ n) {p s₀ : ℝ} (hs₀ : 0 < s₀)
    (hp : p ∈ Icc (1 / (n : ℝ)) (1 / 2))
    (hθ : n * p - 1 ≤ 3 / 4) (hσ1 : 1 / 2 ≤ n * (p * (1 - p)))
    (h₁ : 0 ≤ 1027 / 1000 * (1 - 2 * (p * (1 - p))) - (25067 / 10000 *
      ((n * (p * (1 - p)) + s₀ ^ 2) / (2 * s₀)) * (1 - binomTail n 2 p - 1 / 2) +
        (n * p - 1 - 2 / 3 * (n * p - 1) ^ 3 / n + 2 / 5 * (n * p - 1) ^ 5 / n ^ 2)))
    (h₂ : 0 ≤ 1027 / 1000 * (1 - 2 * (p * (1 - p))) -
      (n * p - 1 - 2 / 3 * (n * p - 1) ^ 3 / n + 2 / 5 * (n * p - 1) ^ 5 / n ^ 2)) :
    err n 1 p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hθ0 : 0 ≤ n * p - 1 := by
    have := mul_le_mul_of_nonneg_left hp.1 hn0.le
    rw [mul_one_div_cancel hn0.ne'] at this
    linarith
  have hσ : 0 < √(n * (p * (1 - p))) := sqrt_pos.mpr (by linarith)
  have hσ2 : √(n * (p * (1 - p))) ^ 2 = n * (p * (1 - p)) := sq_sqrt (by linarith)
  have hσ4 : n * (p * (1 - p)) ≤ n / 4 := by
    linarith only [mul_nonneg hn0.le (sq_nonneg (p - 1 / 2))]
  have hnorm := window_normal hn0 hσ1 hσ4 hθ0 hθ
  rw [Psi_zero] at hnorm
  have hx : (((1 : ℕ) : ℝ) - n * p) / √(n * (p * (1 - p))) =
      -((n * p - 1) / √(n * (p * (1 - p)))) := by
    rw [← neg_div]; congr 1; push_cast; ring
  have herr : err n 1 p = √(n * (p * (1 - p))) * √(2 * π) * (1 - binomTail n 2 p - 1 / 2) +
      √(n * (p * (1 - p))) * (Psi ((n * p - 1) / √(n * (p * (1 - p)))) - √(2 * π) / 2) := by
    rw [err, hx, Psi_neg]; ring
  have hT : 1027 / 1000 * (1 - 2 * (p * (1 - p))) ≤ cE * (1 - 2 * (p * (1 - p))) :=
    mul_le_mul_of_nonneg_right cE_lower (by linarith only [sq_nonneg (p - 1 / 2)])
  rw [herr]
  rcases le_total 0 (1 - binomTail n 2 p - 1 / 2) with h | h
  · have h₃ : √(n * (p * (1 - p))) * √(2 * π) ≤
        (n * (p * (1 - p)) + s₀ ^ 2) / (2 * s₀) * (25067 / 10000) := by
      apply mul_le_mul _ sqrt_two_pi_le sqrt_two_pi_pos.le (by positivity)
      rw [le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (√(n * (p * (1 - p))) - s₀), hσ2]
    have := mul_le_mul_of_nonneg_right h₃ h
    linarith only [h₁, hnorm, hT, this]
  · have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hσ.le sqrt_two_pi_pos.le) h
    linarith only [h₂, hnorm, hT, this]

/-- For `n ≤ 7` and `k / n ≤ p < 1`, the target holds if `0 < k / n < 1/3` or `(n, k) = (3, 1)`. -/
private lemma err_right_pairs {n k : ℕ} (hk : 0 < k) (hkn : 2 * k < n) (hn7 : n ≤ 7)
    (h : 3 * k < n ∨ n = 3) {κ p : ℝ} (hκ : κ = (k : ℝ) / n) (hp : p ∈ Ico κ 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  -- window up to `K` and comparison beyond it
  have split (K μ : ℝ) (hK : K ∈ Ioo (0 : ℝ) 1) (hKμ : (n + 1 / 3) * K = k + 2 / 3 + μ)
      (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1 / (16 * n)) (hμ2 : μ ≤ 1 / 48)
      (hF : 1 - binomTail n (k + 1) K ≤ 1 / 2)
      (hw : ∀ p ∈ Icc κ K, err n k p ≤ cE * (1 - 2 * (p * (1 - p)))) :
      err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
    rcases le_or_gt p K with h' | h'
    · exact hw p ⟨hp.1, h'⟩
    · exact err_right_small (by omega) hK hKμ hμ hμ1 hμ2 hF ⟨h', hp.2⟩
  -- the window estimate up to a point `K` where the bracket is still nonnegative
  have low (K : ℝ) (hn5 : 5 ≤ n) (h3 : 3 * k < n) (hKκ : κ ≤ K) (hK1 : n * (K - κ) ≤ 3 / 4)
      (hb : 0 ≤ (2 - κ) / 3 - n * (K - κ) - (n * (K - κ)) ^ 2 * (1 / n) / (2 * (1 - κ)) +
        (n * (K - κ)) ^ 3 / (3 * k * (2 * (1 - κ)))) :
      ∀ p ∈ Icc κ K, err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
    intro p hp
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (Nat.cast_pos.mpr hk) hn
    have hκ3 : κ ≤ 1 / 3 := by
      rw [hκ, div_le_div_iff₀ hn (by norm_num)]
      have : 3 * (k : ℝ) ≤ n := by exact_mod_cast h3.le
      linarith
    have h₁ : n * (p - κ) ≤ n * (K - κ) := mul_le_mul_of_nonneg_left (by linarith [hp.2]) hn.le
    have h₂ : 0 ≤ n * (p - κ) := mul_nonneg hn.le (by linarith [hp.1])
    refine err_window_low_all hk h3 hn5 hκ (t := n * (p - κ)) h₂ (h₁.trans hK1)
      (by field_simp; ring) (hb.trans ?_)
    exact bracket_anti hκ0 hκ3 (by positivity) (by exact_mod_cast hk) h₂ h₁ hK1
  have hk3 : k ≤ 3 := by omega
  have hn3 : 3 ≤ n := by omega
  interval_cases n <;> interval_cases k <;> try omega
  · -- `(3, 1)`
    refine split (1 / 2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
      (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose]) ?_
    intro p hp
    have hp1 : 1 / 3 ≤ p := by have := hp.1; rw [hκ] at this; norm_num at this; linarith
    have hF : 1 - binomTail 3 2 p = (1 - p) ^ 2 * (1 + 2 * p) := by
      simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]; ring
    -- the three inequalities are nonnegative combinations of such products
    have b (i j : ℕ) : 0 ≤ (1 / 2 - p) ^ i * (p - 1 / 3) ^ j :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hp.2) i) (pow_nonneg (sub_nonneg.mpr hp1) j)
    refine err_window_pair (n := 3) (s₀ := 21 / 25) (by norm_num) (by norm_num)
      ⟨by norm_num; linarith, hp.2⟩ (by norm_num; linarith [hp.2]) ?_ ?_ ?_ <;>
      norm_num [hF] <;> linarith only [b 5 0, b 4 1, b 3 2, b 2 3, b 1 4, b 0 5]
  · -- `(4, 1)`
    refine split (97 / 250) (11 / 750) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose]) ?_
    intro p hp
    have hp1 : 1 / 4 ≤ p := by have := hp.1; rw [hκ] at this; norm_num at this; linarith
    have hF : 1 - binomTail 4 2 p = (1 - p) ^ 3 * (1 + 3 * p) := by
      simp [binomTail, Finset.sum_Icc_succ_top, Nat.choose]; ring
    have b (i j : ℕ) : 0 ≤ (97 / 250 - p) ^ i * (p - 1 / 4) ^ j :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hp.2) i) (pow_nonneg (sub_nonneg.mpr hp1) j)
    refine err_window_pair (n := 4) (s₀ := 19 / 20) (by norm_num) (by norm_num)
      ⟨by norm_num; linarith, by linarith [hp.2]⟩ (by norm_num; linarith [hp.2]) ?_ ?_ ?_ <;>
      norm_num [hF] <;> linarith only [b 6 0, b 5 1, b 4 2, b 3 3, b 2 4, b 1 5, b 0 6]
  · -- `(5, 1)`
    have hκ' : κ = 1 / 5 := by rw [hκ]; norm_num
    refine split (157 / 500) (3 / 375) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose])
      (low _ (by norm_num) (by norm_num) ?_ ?_ ?_) <;> rw [hκ'] <;> norm_num
  · -- `(6, 1)`
    have hκ' : κ = 1 / 6 := by rw [hκ]; norm_num
    refine split (529 / 2000) (17 / 2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose])
      (low _ (by norm_num) (by norm_num) ?_ ?_ ?_) <;> rw [hκ'] <;> norm_num
  · -- `(7, 1)`
    have hκ' : κ = 1 / 7 := by rw [hκ]; norm_num
    rcases le_or_gt p (23 / 100) with h' | h'
    · refine low (23 / 100) (by norm_num) (by norm_num) ?_ ?_ ?_ p ⟨hp.1, h'⟩ <;>
        rw [hκ'] <;> norm_num
    · exact err_right_quad (K := 23 / 100) (μ := 1 / 50) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose]) (by norm_num) ⟨h', hp.2⟩
  · -- `(7, 2)`
    have hκ' : κ = 2 / 7 := by rw [hκ]; norm_num
    refine split (729 / 2000) (19 / 3000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose])
      (low _ (by norm_num) (by norm_num) ?_ ?_ ?_) <;> rw [hκ'] <;> norm_num

/-- For `0 < k` and `2 * k < n`, the target holds for `k / n ≤ p < 1` if `3 * k < n` or `n = 3` (in
which case `k = 1`). -/
lemma err_right_low {n k : ℕ} (hk : 0 < k) (hkn : 2 * k < n) (h : 3 * k < n ∨ n = 3) {κ p : ℝ}
    (hκ : κ = (k : ℝ) / n) (hp : p ∈ Ico κ 1) : err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  rcases le_or_gt 8 n with h8 | h8
  · have h3 : 3 * k < n := by omega
    rcases lt_or_ge (5 * k) n with h5 | h5
    · exact err_right_low_a hk h3 h8 h5 hκ hp
    · exact err_right_low_b hk h3 h8 h5 hκ hp
  · exact err_right_pairs hk hkn (by omega) h hκ hp

end BerryEsseenWanted.SchulzBernoulliOptimum.Internal
