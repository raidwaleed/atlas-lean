/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA357513
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the OEIS A357513 supercongruence

The examples check values of the numerator, apply the theorem at the primes `3`, `5` and `11`,
and show that the congruence fails at the two primes the theorem leaves out, `2` and `7`.
-/

namespace MathlibExtTest.NumberTheory.OeisA357513

open MathlibExt.NumberTheory.OeisA357513Wanted

/-- The numerators at `0` to `6`. -/
example : (List.range 7).map a = [0, 4, 81, 14651, 956875, 1335793103, 697621869] := by
  decide +kernel

example : (a (3 - 1) : ℤ) ≡ 0 [ZMOD (3 : ℕ) ^ 4] :=
  a357513_supercongruence_holds 3 (by norm_num) (by norm_num) (by norm_num)

example : (a (5 - 1) : ℤ) ≡ 0 [ZMOD (5 : ℕ) ^ 4] :=
  a357513_supercongruence_holds 5 (by norm_num) (by norm_num) (by norm_num)

/-- The theorem gives a divisibility of the numerator at `10`. -/
example : 11 ^ 4 ∣ a 10 := by
  have h := a357513_supercongruence_holds 11 (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast Int.modEq_zero_iff_dvd.mp h

/-- The computed values agree with the theorem at `3` and `5`. -/
example : 3 ^ 4 ∣ a (3 - 1) ∧ 5 ^ 4 ∣ a (5 - 1) := by
  decide +kernel

/-- The bound `3 ≤ p` is needed. -/
example : ¬ (a (2 - 1) : ℤ) ≡ 0 [ZMOD (2 : ℕ) ^ 4] := by
  decide +kernel

/-- The hypothesis `p ≠ 7` is needed. -/
example : ¬ (a (7 - 1) : ℤ) ≡ 0 [ZMOD (7 : ℕ) ^ 4] := by
  decide +kernel

end MathlibExtTest.NumberTheory.OeisA357513
