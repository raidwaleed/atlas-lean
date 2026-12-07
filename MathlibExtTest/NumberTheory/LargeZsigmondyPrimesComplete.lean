/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.LargeZsigmondyPrimesComplete

open MetaMathlibExt

namespace LargeZsigmondyPrimesCompleteTest

-- Positive test: `isLargeZsigmondyPrime_two_one_three_seven`
example : IsLargeZsigmondyPrime 2 1 3 7 :=
  isLargeZsigmondyPrime_two_one_three_seven

-- Positive test: `padicValInt_homogenizedCyclotomic_odd` (all 3 branches at a=2, b=1, p=7, k=3)
example : padicValInt 7 (homogenizedCyclotomic 3 (2 : ℤ) 1) =
    padicValInt 7 ((2 : ℤ) ^ 3 - (1 : ℤ) ^ 3) := by
  have h := padicValInt_homogenizedCyclotomic_odd (a := 2) (b := 1) (n := 3) (p := 7) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun m hm hm3 => by interval_cases m <;> decide)
  exact h.1 rfl

example : padicValInt 7 (homogenizedCyclotomic 21 (2 : ℤ) 1) = 1 := by
  have h := padicValInt_homogenizedCyclotomic_odd (a := 2) (b := 1) (n := 21) (p := 7) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun m hm hm3 => by interval_cases m <;> decide)
  exact h.2.1 ⟨1, le_rfl, by decide⟩

example : padicValInt 7 (homogenizedCyclotomic 4 (2 : ℤ) 1) = 0 := by
  have h := padicValInt_homogenizedCyclotomic_odd (a := 2) (b := 1) (n := 4) (p := 7) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun m hm hm3 => by interval_cases m <;> decide)
  refine h.2.2 (by decide) ?_
  rintro ⟨β, hβ, h4⟩
  have : 7 ^ 1 ≤ 7 ^ β := Nat.pow_le_pow_right (by decide) hβ
  have : 7 * 3 ≤ 7 ^ β * 3 := Nat.mul_le_mul_right 3 this
  omega

-- Positive test: `prime_dvd_homogenizedCyclotomic_cases` at a=2, b=1, n=3, p=7, k=3
example : (7 = 2 ∧ ∃ β, 1 ≤ β ∧ 3 = 2 ^ β) ∨
    (3 ≤ 7 ∧ 3 = 3 ∧
      IntegerSequence.IsPrimitivePrimeDivisor (fun m => (2 : ℤ) ^ m - (1 : ℤ) ^ m) 3 7) ∨
    (7 ∈ (3 : ℕ).primeFactors ∧ (∀ r ∈ (3 : ℕ).primeFactors, r ≤ 7) ∧ 2 < 7 ∧
      (∃ β, 1 ≤ β ∧ 3 = 7 ^ β * 3) ∧
      padicValInt 7 (homogenizedCyclotomic 3 (2 : ℤ) 1) = 1) := by
  have hΦ3 : homogenizedCyclotomic 3 (2 : ℤ) 1 = 7 := by
    have h1 := prod_divisors_homogenizedCyclotomic (by decide : 0 < 3) (2 : ℤ) 1
    have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
    rw [hdiv, Finset.prod_pair (by decide), homogenizedCyclotomic_one] at h1
    linarith
  exact prime_dvd_homogenizedCyclotomic_cases (a := 2) (b := 1) (n := 3) (p := 7) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by push_cast; rw [hΦ3])
    (by decide) (by decide) (fun m hm hm3 => by interval_cases m <;> decide)

-- Positive test: `eq_sub_one_of_not_isLargeZsigmondyPrime` at a=2, b=1, n=4, q=5
example : (4 : ℕ) = 5 - 1 := by
  have hprim : IntegerSequence.IsPrimitivePrimeDivisor
      (fun m => (2 : ℤ) ^ m - (1 : ℤ) ^ m) 4 5 := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro s hs hs4
    interval_cases s <;> decide
  have hnotlg : ¬ IsLargeZsigmondyPrime 2 1 4 5 := by
    rintro ⟨_, hsq | hgt⟩
    · revert hsq; decide
    · omega
  exact eq_sub_one_of_not_isLargeZsigmondyPrime (a := 2) (b := 1) (n := 4) (q := 5)
    (by decide) (by decide) (by decide) (by decide) hprim hnotlg

-- Positive test: `exists_isLargeZsigmondyPrime_of_lt` at a=3, b=1, n=3 (Φ_3(3, 1) = 13 > 12)
example : ∃ p, IsLargeZsigmondyPrime 3 1 3 p := by
  have hΦ3 : homogenizedCyclotomic 3 (3 : ℤ) 1 = 13 := by
    have h1 := prod_divisors_homogenizedCyclotomic (by decide : 0 < 3) (3 : ℤ) 1
    have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
    rw [hdiv, Finset.prod_pair (by decide), homogenizedCyclotomic_one] at h1
    linarith
  refine exists_isLargeZsigmondyPrime_of_lt (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_
  intro q hq
  have hqle : q ≤ 3 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors hq)
  push_cast
  rw [hΦ3]
  omega

-- Positive tests: `exists_isLargeZsigmondyPrime_of_not_mem`
example : ∃ p, IsLargeZsigmondyPrime 2 1 5 p :=
  exists_isLargeZsigmondyPrime_of_not_mem (by decide) (by decide) (by decide) (by decide)
    (by decide)

example : ∃ p, IsLargeZsigmondyPrime 3 2 7 p :=
  exists_isLargeZsigmondyPrime_of_not_mem (by decide) (by decide) (by decide) (by decide)
    (by decide)

-- Positive test: `exists_isLargeZsigmondyPrime_iff` at non-exceptional (3, 2, 4)
example : ∃ p, IsLargeZsigmondyPrime 3 2 4 p := by
  rw [exists_isLargeZsigmondyPrime_iff (by decide) (by decide) (by decide) (by decide)]
  simp only [show (4 : ℕ) ≠ 2 by decide, false_and, false_or]
  decide

-- Negative boundary test for `exists_isLargeZsigmondyPrime_of_not_mem`:
-- All other hypotheses hold (`0 < 1`, `1 < 2`, `2.Coprime 1`, `1 < 4`), ONLY `n ∉ {2,4,6,10,12,18}`
-- fails at `n = 4`, and indeed there is NO large Zsigmondy prime for `(2, 1, 4)`.
example : ¬ ∃ p, IsLargeZsigmondyPrime 2 1 4 p := by
  rw [exists_isLargeZsigmondyPrime_iff (by decide) (by decide) (by decide) (by decide)]
  push Not
  exact Or.inr (Or.inl ⟨rfl, by decide⟩)

-- Negative boundary tests for `exists_isLargeZsigmondyPrime_iff` at `n = 2` and `n = 18`:
example : ¬ ∃ p, IsLargeZsigmondyPrime 5 3 2 p := by
  rw [exists_isLargeZsigmondyPrime_iff (by decide) (by decide) (by decide) (by decide)]
  push Not
  exact Or.inl ⟨rfl, 3, Or.inl (by decide)⟩

example : ¬ ∃ p, IsLargeZsigmondyPrime 2 1 18 p := by
  rw [exists_isLargeZsigmondyPrime_iff (by decide) (by decide) (by decide) (by decide)]
  push Not
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

end LargeZsigmondyPrimesCompleteTest
