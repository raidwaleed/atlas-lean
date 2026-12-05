/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ReverseDivisorComplete

/-!
# Tests for reverse divisors: quotients 4 and 9, and non-basic quotient-9 block structure
-/

namespace MathlibExt.NumberTheory.Digits.ReverseDivisorWanted.Test

/-- Positive check for `reverseDigits_eq_four_or_nine_mul`: every reverse divisor has quotient
`4` or `9`. -/
example (n : ℕ) (h : IsReverseDivisor n) :
    Nat.reverseDigits 10 n = 4 * n ∨ Nat.reverseDigits 10 n = 9 * n :=
  reverseDigits_eq_four_or_nine_mul n h

/-- Concrete positive check: `1089` is a quotient-`9` reverse divisor (`9801 = 9 * 1089`). -/
example : Nat.reverseDigits 10 1089 = 4 * 1089 ∨ Nat.reverseDigits 10 1089 = 9 * 1089 :=
  reverseDigits_eq_four_or_nine_mul 1089 ⟨by decide, 9, by decide, by decide⟩

/-- Concrete positive check: `2178` is a quotient-`4` reverse divisor (`8712 = 4 * 2178`). -/
example : Nat.reverseDigits 10 2178 = 4 * 2178 ∨ Nat.reverseDigits 10 2178 = 9 * 2178 :=
  reverseDigits_eq_four_or_nine_mul 2178 ⟨by decide, 4, by decide, by decide⟩

/-- Positive check for `reverseDivisor_nine_nonbasic_blocks`: the smallest non-basic quotient-`9`
reverse divisor `10891089` has `(11 * 10891089)*` beginning with `97` and ending with `11`. -/
example :
    (∃ t m : ℕ, m < 10 ^ t ∧ Nat.reverseDigits 10 (11 * 10891089) = 97 * 10 ^ t + m) ∧
      Nat.reverseDigits 10 (11 * 10891089) % 100 = 11 := by
  have hnb : ∀ r : ℕ, 10891089 ≠ 11 * (10 ^ (r + 2) - 1) := by
    intro r hr
    match r with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact absurd hr (by decide)
    | r + 6 =>
      have : 10 ^ 8 ≤ 10 ^ (r + 6 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have h := (reverseDivisor_nine_nonbasic_blocks 10891089 (by decide) (by decide) hnb).2 0
    ⟨4, 1089, by decide, by decide⟩ (by decide)
  exact h.1 rfl

/-- Negative boundary check: `100` is not a reverse divisor (its reversal is `1 < 2 * 100`). -/
example : ¬ IsReverseDivisor 100 := by
  rintro ⟨_, k, hk, hrev⟩
  have h1 : Nat.reverseDigits 10 100 = 1 := by decide
  omega

end MathlibExt.NumberTheory.Digits.ReverseDivisorWanted.Test
