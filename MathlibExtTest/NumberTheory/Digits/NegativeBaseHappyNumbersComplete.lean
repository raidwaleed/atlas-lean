/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `NegativeBaseHappyNumbersComplete`

Positive tests for every public theorem in
`MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersComplete`, together with negative boundary
tests showing the necessity of the parity and base-size hypotheses.
-/

namespace MathlibExtTest.NumberTheory.Digits.NegativeBaseHappyNumbersComplete

open MetaMathlibExt

/-! ## Positive tests -/

example : negBaseSqDigitSum (-7) 5 = 25 := by
  simpa using negBaseSqDigitSum_of_digit (b := -7) (d := 5) (by norm_num) (by norm_num)

example : negBaseSqDigitSum (-10) (-1) = 82 ∧ negBaseSqDigitSum (-4) 5 = 11 :=
  ⟨negBaseSqDigitSum_samples.1, negBaseSqDigitSum_samples.2.2⟩

example : IsNegBaseHappy (-5) 1 :=
  isNegBaseHappy_one (by norm_num)

example : (1 : ℤ) ∈ negBaseSqDigitCycles (-5) :=
  one_mem_negBaseSqDigitCycles (by norm_num)

example : IsNegBaseHappy (-3) 13 :=
  (isNegBaseHappy_neg_three_iff.2 13).mpr (by decide)

example : IsNegBaseHappy (-3) (-7) :=
  (isNegBaseHappy_neg_three_iff.2 (-7)).mpr (by decide)

example : ∃ m : ℤ, IsNegBaseHappy (-3) m ∧ IsNegBaseHappy (-3) (m + 2) ∧
    IsNegBaseHappy (-3) (m + 4) := by
  obtain ⟨n, hn⟩ := isNegBaseHappy_neg_three_iff.1
  exact ⟨n, by simpa using hn 0, by simpa using hn 1, by simpa using hn 2⟩

example : ∃ n : ℤ, IsNegBaseHappy (-4) n ∧ IsNegBaseHappy (-4) (n + 1) ∧
    IsNegBaseHappy (-4) (n + 2) := by
  obtain ⟨n, hn⟩ := isNegBaseHappy_consecutive_runs_small (-4) (Or.inl rfl) 3
  exact ⟨n, by simpa using hn 0 (by omega), by simpa using hn 1 (by omega),
    by simpa using hn 2 (by omega)⟩

example : ∃ n : ℤ, ∀ i : ℕ, i < 5 → IsNegBaseHappy (-10) (n + i) :=
  isNegBaseHappy_consecutive_runs_small (-10) (Or.inr (Or.inr (Or.inr rfl))) 5

example : ∃ n : ℤ, IsNegBaseHappy (-5) n ∧ IsNegBaseHappy (-5) (n + 2) ∧
    IsNegBaseHappy (-5) (n + 4) := by
  obtain ⟨n, hn⟩ := isNegBaseHappy_two_consecutive_runs_odd (-5) (by norm_num) (by decide) 3
  exact ⟨n, by simpa using hn 0 (by omega), by simpa using hn 1 (by omega),
    by simpa using hn 2 (by omega)⟩

example : ∃ n : ℤ, ∀ i : ℕ, i < 4 → IsNegBaseHappy (-9) (n + 2 * i) :=
  isNegBaseHappy_two_consecutive_runs_odd (-9) (by norm_num) (by decide) 4

example : ∃ n : ℤ, ∀ i : ℕ, i < 5 → IsNegBaseHappy (-12) (n + i) :=
  isNegBaseHappy_consecutive_runs_even (-12) (by norm_num) (by decide) 5

/-! ## Negative boundary tests -/

/-- Even integers are not `(-3)`-happy. -/
example : ¬ IsNegBaseHappy (-3) 2 := by
  intro h
  exact absurd ((isNegBaseHappy_neg_three_iff.2 2).mp h) (by decide)

example : ¬ IsNegBaseHappy (-3) (-4) := by
  intro h
  exact absurd ((isNegBaseHappy_neg_three_iff.2 (-4)).mp h) (by decide)

/-- The upper bound `d < -b` in `negBaseSqDigitSum_of_digit` is sharp: at `d = -b = 4`,
`S_{2,-4}(4) = 10 ≠ 16`. -/
example : negBaseSqDigitSum (-4) 4 ≠ 4 ^ 2 := by
  decide

/-- The hypothesis `Even b` in `isNegBaseHappy_consecutive_runs_even` cannot be dropped:
in base `-3` (odd, with `b = -3`) there are no two consecutive `(-3)`-happy integers. -/
example : ¬ ∃ n : ℤ, ∀ i < 2, IsNegBaseHappy (-3) (n + i) := by
  rintro ⟨n, hn⟩
  have h0 : n ≡ 1 [ZMOD 2] := (isNegBaseHappy_neg_three_iff.2 n).mp (by simpa using hn 0 (by omega))
  have h1 : n + 1 ≡ 1 [ZMOD 2] :=
    (isNegBaseHappy_neg_three_iff.2 (n + 1)).mp (by simpa using hn 1 (by omega))
  have hdiff : (1 : ℤ) ≡ 0 [ZMOD 2] := by
    simpa using h1.sub h0
  exact absurd hdiff (by decide)

/-- The hypothesis `b ≤ -4` in `isNegBaseHappy_consecutive_runs_even` is sharp:
in base `-2` (even, violating `b ≤ -4`) there are no two consecutive `(-2)`-happy integers. -/
example : ¬ ∃ n : ℤ, ∀ i < 2, IsNegBaseHappy (-2) (n + i) := by
  rintro ⟨n, hn⟩
  have h0 : n ≡ 1 [ZMOD 3] := (isNegBaseHappy_neg_two_iff.2 n).mp (by simpa using hn 0 (by omega))
  have h1 : n + 1 ≡ 1 [ZMOD 3] :=
    (isNegBaseHappy_neg_two_iff.2 (n + 1)).mp (by simpa using hn 1 (by omega))
  have hdiff : (1 : ℤ) ≡ 0 [ZMOD 3] := by
    simpa using h1.sub h0
  exact absurd hdiff (by decide)

end MathlibExtTest.NumberTheory.Digits.NegativeBaseHappyNumbersComplete
