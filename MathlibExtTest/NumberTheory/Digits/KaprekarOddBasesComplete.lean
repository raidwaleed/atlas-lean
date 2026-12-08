/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.KaprekarOddBasesComplete
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.KaprekarOddBasesCompleteTest

open MetaMathlibExt

/-- Positive nonzero test for `kaprekar_card_maximal_cycles` in base `B = 7` (`q = 3`):
`(3, 1)` has minimal period `3`, and there are `3 * ((3 - 1) / 2) = 3` points of period `3`. -/
theorem test_maximal_cycles_base7 :
    ((kaprekarFourDigitStates 7).filter fun d =>
        Function.minimalPeriod (kaprekarFourDigitStep 7) d = 3).card = 3 := by
  have heq : ∃ d ∈ kaprekarFourDigitStates 7,
      Function.minimalPeriod (kaprekarFourDigitStep 7) d = (7 - 1) / 2 := by
    refine (kaprekar_minimalPeriod_le_and_eq_iff 7 ⟨3, by norm_num⟩ (by norm_num)).2.mpr ?_
    refine ⟨by norm_num, by decide, ?_⟩
    exact projectiveOrderTwo_examples.1
  simpa using kaprekar_card_maximal_cycles 7 ⟨3, by norm_num⟩ (by norm_num) heq

/-- Positive nonzero test for `kaprekar_card_maximal_cycles` in base `B = 11` (`q = 5`):
there are `5 * ((5 - 1) / 2) = 10` points (two terminal cycles) of maximal period `5`. -/
theorem test_maximal_cycles_base11 :
    ((kaprekarFourDigitStates 11).filter fun d =>
        Function.minimalPeriod (kaprekarFourDigitStep 11) d = 5).card = 10 := by
  have heq : ∃ d ∈ kaprekarFourDigitStates 11,
      Function.minimalPeriod (kaprekarFourDigitStep 11) d = (11 - 1) / 2 := by
    refine (kaprekar_minimalPeriod_le_and_eq_iff 11 ⟨5, by norm_num⟩ (by norm_num)).2.mpr ?_
    refine ⟨by norm_num, by decide, ?_⟩
    exact projectiveOrderTwo_examples.2.2.1
  simpa using kaprekar_card_maximal_cycles 11 ⟨5, by norm_num⟩ (by norm_num) heq

/-- Positive nonzero test for `kaprekar_card_minimalPeriod_eq` in composite odd base `B = 9`
and period `L = 3`: exercises both same-orbit (`μ(3) = 1`) and cross-orbit (`μ(1) = 1, μ(3) = 1`)
terms, yielding `3 * (1 * 1 + 0 + 0 + 1 * 1 * 1) = 6` points of minimal period `3`. -/
theorem test_minimalPeriod_eq_base9_L3 :
    ((kaprekarFourDigitStates 9).filter fun d =>
        Function.minimalPeriod (kaprekarFourDigitStep 9) d = 3).card = 6 := by
  have h := kaprekar_card_minimalPeriod_eq 9 ⟨4, by norm_num⟩ (by norm_num) 3 (by norm_num)
  dsimp only at h
  rw [h]
  have hlam3 : projectiveOrderTwo 3 = 1 :=
    projectiveOrderTwo_eq_of (by norm_num) (by decide) (by decide)
  have hlam9 : projectiveOrderTwo 9 = 3 := projectiveOrderTwo_examples.2.1
  have hdiv9 : (9 : ℕ).divisors = {1, 3, 9} := by decide
  have hdiv3 : (3 : ℕ).divisors = {1, 3} := by decide
  have hμ1 : (∑ n ∈ (9 : ℕ).divisors with 1 < n ∧ projectiveOrderTwo n = 1,
      n.totient / (2 * 1)) = 1 := by
    rw [hdiv9]
    have hfilt : (({1, 3, 9} : Finset ℕ).filter fun n => 1 < n ∧ projectiveOrderTwo n = 1) =
        {3} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h1, h2⟩
        · omega
        · rfl
        · rw [hlam9] at h2; omega
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by norm_num, hlam3⟩
    rw [hfilt, Finset.sum_singleton]
    decide
  have hμ3 : (∑ n ∈ (9 : ℕ).divisors with 1 < n ∧ projectiveOrderTwo n = 3,
      n.totient / (2 * 3)) = 1 := by
    rw [hdiv9]
    have hfilt : (({1, 3, 9} : Finset ℕ).filter fun n => 1 < n ∧ projectiveOrderTwo n = 3) =
        {9} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h1, h2⟩
        · omega
        · rw [hlam3] at h2; omega
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by norm_num, hlam9⟩
    rw [hfilt, Finset.sum_singleton]
    decide
  have hμ6 : (∑ n ∈ (9 : ℕ).divisors with 1 < n ∧ projectiveOrderTwo n = 6,
      n.totient / (2 * 6)) = 0 := by
    rw [hdiv9]
    refine Finset.sum_eq_zero fun n hn => ?_
    obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · omega
    · rw [hlam3] at h2; omega
    · rw [hlam9] at h2; omega
  have hpair3 : (((3 : ℕ).divisors ×ˢ (3 : ℕ).divisors).filter
      fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = 3) = {(1, 3)} := by
    rw [hdiv3]; decide
  rw [hpair3, Finset.sum_singleton, hμ1, hμ3, hμ6]
  norm_num

/-- Genuine negative boundary test: dropping `3 < B` (taking `B = 3`, which is odd, with `L = 2`,
where `0 < L` holds) causes the formula of `kaprekar_card_minimalPeriod_eq` to fail!
In base `3`, `(1, 1) ↔ (2, 0)` is a cycle of minimal period `2` (`2` states), while the formula
evaluates to `0`. -/
theorem test_negative_boundary_base3_L2 :
    let μ : ℕ → ℕ := fun a =>
      ∑ n ∈ (3 : ℕ).divisors with 1 < n ∧ projectiveOrderTwo n = a, n.totient / (2 * a)
    ((kaprekarFourDigitStates 3).filter fun d =>
        Function.minimalPeriod (kaprekarFourDigitStep 3) d = 2).card ≠
      2 * (μ 2 * ((2 - 1) / 2) + μ (2 * 2) + (μ 2).choose 2 * 2 +
        ∑ p ∈ ((2 : ℕ).divisors ×ˢ (2 : ℕ).divisors).filter
          (fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = 2),
          μ p.1 * μ p.2 * Nat.gcd p.1 p.2) := by
  intro μ
  have hlam3 : projectiveOrderTwo 3 = 1 :=
    projectiveOrderTwo_eq_of (by norm_num) (by decide) (by decide)
  have hdiv3 : (3 : ℕ).divisors = {1, 3} := by decide
  have hμ_ne1 : ∀ a ≠ 1, μ a = 0 := by
    intro a ha
    dsimp only [μ]
    rw [hdiv3]
    refine Finset.sum_eq_zero fun n hn => ?_
    obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · omega
    · rw [hlam3] at h2; exact absurd h2.symm ha
  have hpair2 : (((2 : ℕ).divisors ×ˢ (2 : ℕ).divisors).filter
      fun p => p.1 < p.2 ∧ Nat.lcm p.1 p.2 = 2) = {(1, 2)} := by decide
  rw [hpair2, Finset.sum_singleton, hμ_ne1 2 (by norm_num), hμ_ne1 (2 * 2) (by norm_num)]
  have hstep1 : kaprekarFourDigitStep 3 (1, 1) = (2, 0) := by
    simp [kaprekarFourDigitStep, List.insertionSort_cons, List.orderedInsert_cons]
  have hstep2 : kaprekarFourDigitStep 3 (2, 0) = (1, 1) := by
    simp [kaprekarFourDigitStep, List.insertionSort_cons, List.orderedInsert_cons]
  have hper11 : Function.minimalPeriod (kaprekarFourDigitStep 3) (1, 1) = 2 := by
    have h2 : Function.IsPeriodicPt (kaprekarFourDigitStep 3) 2 (1, 1) := by
      change (kaprekarFourDigitStep 3) ((kaprekarFourDigitStep 3) (1, 1)) = (1, 1)
      rw [hstep1, hstep2]
    have hle := h2.minimalPeriod_le (by norm_num)
    have hpos := h2.minimalPeriod_pos (by norm_num)
    have hne1 : Function.minimalPeriod (kaprekarFourDigitStep 3) (1, 1) ≠ 1 := by
      intro h1
      have hfix := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
      change kaprekarFourDigitStep 3 (1, 1) = (1, 1) at hfix
      rw [hstep1] at hfix
      exact absurd (congrArg Prod.fst hfix) (by norm_num)
    omega
  have hmem11 : (1, 1) ∈ (kaprekarFourDigitStates 3).filter fun d =>
      Function.minimalPeriod (kaprekarFourDigitStep 3) d = 2 :=
    Finset.mem_filter.mpr ⟨by decide, hper11⟩
  have hpos : 0 < ((kaprekarFourDigitStates 3).filter fun d =>
      Function.minimalPeriod (kaprekarFourDigitStep 3) d = 2).card :=
    Finset.card_pos.mpr ⟨(1, 1), hmem11⟩
  simp only [mul_zero, zero_mul, add_zero, show Nat.choose 0 2 = 0 by decide]
  omega

end MetaMathlibExt.KaprekarOddBasesCompleteTest
