/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.SumRoundoff
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for `abs_nearest_roundoff_le_min_and_isFloat`

Positive nonzero test instantiates `abs_nearest_roundoff_le_min_and_isFloat` at precision $p = 2$
with $a = 4$, $b = 3/4$, verifying both the addition rounding $r = 4$ (nonzero error $-3/4$) and
subtraction rounding $r = 3$ (nonzero error $-1/4$). The negative boundary test drops only
`IsFloat 2 b` by taking $b = 5/8$, where $r = 4$ is still a nearest $2$-bit float to
$a + b = 37/8$, yet the roundoff error $r - (a + b) = -5/8$ is not a $2$-bit float.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloatingPoint.SumRoundoffTest

private lemma isFloat_two_nearest_four {x : ℝ} (hxlo : 4 ≤ x) (hxhi : x ≤ 5) :
    ∀ f : ℝ, IsFloat 2 f → |(4 : ℝ) - x| ≤ |f - x| := by
  rintro f ⟨m, e, hm, rfl⟩
  by_cases hfle : (m : ℝ) * 2 ^ e ≤ 4
  · rw [abs_of_nonpos (show (4 : ℝ) - x ≤ 0 by linarith),
      abs_of_nonpos (show (m : ℝ) * 2 ^ e - x ≤ 0 by linarith)]
    linarith
  · push Not at hfle
    have hm_pos : 0 < m := by
      by_contra h
      push Not at h
      have : (m : ℝ) * 2 ^ e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h)
        (two_zpow_pos e).le
      linarith
    have hm_le : m ≤ 3 := by
      have : -4 < m ∧ m < 4 := abs_lt.mp (by simpa using hm)
      omega
    have he_ge : 1 ≤ e := by
      by_contra h
      push Not at h
      have he0 : (2 : ℝ) ^ e ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show e ≤ 0 by omega)
      have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast hm_le
      nlinarith [two_zpow_pos (K := ℝ) e]
    have hge6 : (6 : ℝ) ≤ (m : ℝ) * 2 ^ e := by
      rcases eq_or_lt_of_le he_ge with rfl | he2
      · have hm3 : (3 : ℤ) ≤ m := by
          by_contra h
          push Not at h
          have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
          norm_num at hfle
          linarith
        have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
        norm_num
        linarith
      · have he2' : (4 : ℝ) ≤ (2 : ℝ) ^ e := by
          have : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ e :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          norm_num at this
          exact this
        rcases eq_or_lt_of_le (show (1 : ℤ) ≤ m by omega) with h1 | h2
        · -- `m = 1`: `2^e > 4` implies `e ≥ 3`, so `2^e ≥ 8 ≥ 6`
          have hm1 : m = 1 := by omega
          subst hm1
          have he3 : (3 : ℤ) ≤ e := by
            by_contra h
            push Not at h
            have heeq : e = 2 := by omega
            subst heeq
            norm_num at hfle
          have : (2 : ℝ) ^ (3 : ℤ) ≤ (2 : ℝ) ^ e :=
            zpow_le_zpow_right₀ (by norm_num) he3
          norm_num at this ⊢
          linarith
        · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
          nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- Positive nonzero test at $p = 2$, $a = 4$, $b = 3/4$: verifies both the addition roundoff
bound/representability (nonzero error $-3/4$) and the subtraction clause using `fl 2`. -/
example :
    |(4 : ℝ) - (4 + 3 / 4)| ≤ min |(4 : ℝ)| |(3 / 4 : ℝ)| ∧
    IsFloat 2 ((4 : ℝ) - (4 + 3 / 4)) ∧
    |fl 2 ((4 : ℝ) - 3 / 4) - ((4 : ℝ) - 3 / 4)| ≤ min |(4 : ℝ)| |(3 / 4 : ℝ)| ∧
    IsFloat 2 (fl 2 ((4 : ℝ) - 3 / 4) - ((4 : ℝ) - 3 / 4)) := by
  have ha : IsFloat 2 (4 : ℝ) := ⟨2, 1, by norm_num, by norm_num⟩
  have hb : IsFloat 2 (3 / 4 : ℝ) := ⟨3, -2, by norm_num, by norm_num⟩
  have hmain := abs_nearest_roundoff_le_min_and_isFloat 2 (by omega) 4 (3 / 4) ha hb
  have hadd := hmain.1 4 ha (isFloat_two_nearest_four (by norm_num) (by norm_num))
  have hsub := hmain.2 (fl 2 ((4 : ℝ) - 3 / 4)) (isFloat_fl (by omega) _)
    (fun f hf => abs_fl_sub_le_of_isFloat (by omega) _ hf)
  exact ⟨hadd.1, hadd.2, hsub.1, hsub.2⟩

/-- Negative boundary test dropping only `IsFloat 2 b`: for $p = 2$, $a = 4$, $b = 5/8$,
$r = 4$ is a nearest $2$-bit float to $a + b = 37/8$, yet $r - (a + b) = -5/8$ is not a
$2$-bit float. -/
example :
    1 ≤ 2 ∧ IsFloat 2 (4 : ℝ) ∧ IsFloat 2 (4 : ℝ) ∧
    (∀ f : ℝ, IsFloat 2 f → |(4 : ℝ) - (4 + 5 / 8)| ≤ |f - (4 + 5 / 8)|) ∧
    ¬ IsFloat 2 (5 / 8 : ℝ) ∧
    ¬ IsFloat 2 ((4 : ℝ) - (4 + 5 / 8)) := by
  have hnot58 : ¬ IsFloat 2 (5 / 8 : ℝ) := by
    rintro ⟨m, e, hm, heq⟩
    have hm_lt : |m| < 4 := by simpa using hm
    have hm_bounds : -4 < m ∧ m < 4 := abs_lt.mp hm_lt
    have hm_pos : 0 < m := by
      by_contra h
      push Not at h
      have : (m : ℝ) * 2 ^ e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h)
        (two_zpow_pos e).le
      linarith
    have he_le : e ≤ -3 := by
      by_contra h
      push Not at h
      have he2 : (2 : ℝ) ^ (-2 : ℤ) ≤ (2 : ℝ) ^ e :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
      · have h58 : (5 / 8 : ℝ) = 2 ^ e := by simpa using heq
        have hlt : (2 : ℝ) ^ (-1 : ℤ) < (5 / 8 : ℝ) := by norm_num
        have hgt : (5 / 8 : ℝ) < (2 : ℝ) ^ (0 : ℤ) := by norm_num
        have h1 : (-1 : ℤ) < e :=
          (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).mp (h58 ▸ hlt)
        have h2 : e < 0 :=
          (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).mp (h58 ▸ hgt)
        omega
      · have h58 : (5 / 16 : ℝ) = 2 ^ e := by push_cast at heq; linarith
        have hlt : (2 : ℝ) ^ (-2 : ℤ) < (5 / 16 : ℝ) := by norm_num
        have hgt : (5 / 16 : ℝ) < (2 : ℝ) ^ (-1 : ℤ) := by norm_num
        have h1 : (-2 : ℤ) < e :=
          (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).mp (h58 ▸ hlt)
        have h2 : e < -1 :=
          (zpow_lt_zpow_iff_right₀ (a := (2 : ℝ)) (by norm_num)).mp (h58 ▸ hgt)
        omega
      · norm_num at he2
        push_cast at heq
        linarith
    have hpow : (2 : ℝ) ^ e ≤ 1 / 8 := by
      have : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he_le
      norm_num at this
      exact this
    have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
    nlinarith [two_zpow_pos (K := ℝ) e]
  refine ⟨by omega, ⟨2, 1, by norm_num, by norm_num⟩, ⟨2, 1, by norm_num, by norm_num⟩,
    isFloat_two_nearest_four (by norm_num) (by norm_num), hnot58, ?_⟩
  intro hneg
  apply hnot58
  obtain ⟨m, e, hm, heq⟩ := hneg
  refine ⟨-m, e, by simpa [abs_neg] using hm, ?_⟩
  push_cast
  linarith

end Cslib.Algorithms.Lean.FloatingPoint.SumRoundoffTest
