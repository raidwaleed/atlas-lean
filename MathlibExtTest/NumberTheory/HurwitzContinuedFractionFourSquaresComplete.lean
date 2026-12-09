/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzContinuedFractionFourSquaresComplete

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Complex
open MetaMathlibExt

/-! ### Positive nonzero test: `w = 7, x = 2, y = 3` -/

example :
    let z : ℂ := (2 + 3 * I) / 7
    ∃! n, HurwitzLegal z (n + 1) ∧ ‖hurwitzQ z n‖ ≤ Real.sqrt 7 ∧
      Real.sqrt 7 < ‖hurwitzQ z (n + 1)‖ ∧
      (7 : ℝ) = normSq ((2 + 3 * I) * hurwitzQ z n - 7 * hurwitzP z n) +
        normSq (hurwitzQ z n) := by
  have hw : Odd (7 : ℕ) := ⟨3, by norm_num⟩
  have hsq : ¬ IsSquare (7 : ℕ) := by
    rintro ⟨r, hr⟩
    have : r ≤ 2 ∨ 3 ≤ r := by omega
    rcases this with h | h <;> nlinarith
  have hx : 2 * 2 < 7 := by norm_num
  have hy : 2 * 3 < 7 := by norm_num
  have hmod : 7 ∣ 2 ^ 2 + 3 ^ 2 + 1 := ⟨2, by norm_num⟩
  obtain ⟨n, ⟨hleg, hle, hgt, hfour⟩, huniq⟩ := hurwitz_four_squares 7 2 3 hw hsq hx hy hmod
  -- Since ‖hurwitzQ z n‖^2 is a natural number (sum of two squares) and 7 is not a sum of two
  -- squares (7 ≡ 3 mod 4), ‖hurwitzQ z n‖ ≠ Real.sqrt 7, so the identity holds unconditionally.
  -- In fact, we can check directly that n = 1 has Q_1 = 1 - 2i with ‖Q_1‖^2 = 5 ≠ 7!
  have hne : ‖hurwitzQ ((2 + 3 * I) / 7) n‖ ≠ Real.sqrt 7 := by
    intro heq
    have h7 : normSq (hurwitzQ ((2 + 3 * I) / 7) n) = 7 := by
      rw [normSq_eq_norm_sq, heq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    -- Prove hurwitzQ z n is a Gaussian integer so normSq is a^2 + b^2, impossible mod 4.
    have hgauss : ∀ k, ∃ a b : ℤ,
        (hurwitzPQ ((2 + 3 * I) / 7) k).1.2 = (a : ℂ) + (b : ℂ) * I ∧
        ∃ c d : ℤ, (hurwitzPQ ((2 + 3 * I) / 7) k).2.2 = (c : ℂ) + (d : ℂ) * I := by
      intro k
      induction k with
      | zero => exact ⟨0, 0, by simp [hurwitzPQ], 1, 0, by simp [hurwitzPQ]⟩
      | succ k ih =>
        obtain ⟨a, b, hab, c, d, hcd⟩ := ih
        refine ⟨c, d, hcd, ?_⟩
        set dr : ℤ := ⌊(hurwitzIter ((2 + 3 * I) / 7) (k + 1)).re + 1 / 2⌋
        set di : ℤ := ⌊(hurwitzIter ((2 + 3 * I) / 7) (k + 1)).im + 1 / 2⌋
        refine ⟨dr * c - di * d + a, dr * d + di * c + b, ?_⟩
        simp only [hurwitzPQ, hurwitzDigit, hurwitzRound, hab, hcd]
        dsimp only [dr, di]
        push_cast
        linear_combination (di : ℂ) * (d : ℂ) * I_sq
    obtain ⟨_, _, _, c, d, hcd⟩ := hgauss n
    have hQ : hurwitzQ ((2 + 3 * I) / 7) n = (c : ℂ) + (d : ℂ) * I := hcd
    rw [hQ, normSq_apply] at h7
    simp only [add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add] at h7
    have hZ : c * c + d * d = 7 := by exact_mod_cast h7
    have hmod4 : (c * c + d * d) % 4 = 3 := by omega
    have hsq4 : ∀ u : ℤ, (u * u) % 4 = 0 ∨ (u * u) % 4 = 1 := by
      intro u
      have := Int.emod_nonneg u (by norm_num : (4 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 4)
      rw [Int.mul_emod]
      set r := u % 4
      interval_cases r <;> norm_num
    rcases hsq4 c with hc | hc <;> rcases hsq4 d with hd | hd <;> omega
  refine ⟨n, ⟨hleg, hle, hgt, hfour hne⟩, fun n' ⟨h1, h2, h3, h4⟩ =>
    huniq n' ⟨h1, h2, h3, fun _ => h4⟩⟩

/-! ### Negative boundary test: dropping `¬ IsSquare w` (`w = 1, x = 0, y = 0`) fails -/

example :
    let w : ℕ := 1
    let x : ℕ := 0
    let y : ℕ := 0
    let z : ℂ := (x + y * I) / w
    Odd w ∧ 2 * x < w ∧ 2 * y < w ∧ w ∣ x ^ 2 + y ^ 2 + 1 ∧
      ¬ ∃ n, HurwitzLegal z (n + 1) ∧ ‖hurwitzQ z n‖ ≤ Real.sqrt w ∧
        Real.sqrt w < ‖hurwitzQ z (n + 1)‖ := by
  refine ⟨⟨0, by norm_num⟩, by norm_num, by norm_num, ⟨1, by norm_num⟩, ?_⟩
  rintro ⟨n, hleg, -, -⟩
  have h0 := hleg 0 (Nat.zero_lt_succ n)
  apply h0
  simp only [hurwitzIter, hurwitzDigit, hurwitzRound, Nat.cast_zero, Nat.cast_one,
    zero_mul, add_zero, zero_div, zero_re, zero_im, zero_add]
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (by norm_num)
  rw [hfl]
  simp
