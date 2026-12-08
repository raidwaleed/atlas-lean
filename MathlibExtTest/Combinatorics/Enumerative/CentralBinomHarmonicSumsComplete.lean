/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSumsComplete

namespace MathlibExtTest.Combinatorics.Enumerative.CentralBinomHarmonicSumsComplete

open Finset MetaMathlibExt

/-- Positive test for `centralBinomPowSum_oddHarmonic_recursion` at `n = 2`, `r = 0`:
`S_0^O(2) = 1`. -/
example : centralBinomPowSum oddHarmonic 0 2 = 1 := by
  have h := (centralBinomPowSum_oddHarmonic_recursion 2).1
  rw [show Nat.centralBinom 2 = 6 from rfl] at h
  norm_num [oddHarmonic_succ, oddHarmonic_zero] at h
  exact h

/-- Positive test for `centralBinomPowSum_oddHarmonic_recursion` at `n = 2`, `r = 2`:
both sides equal `25 / 2`. -/
example :
    (2 * (2 : ℕ) + 1 : ℚ) * centralBinomPowSum oddHarmonic 2 2 =
      (2 : ℚ) ^ 2 * ((Nat.centralBinom 2 : ℚ) / 4 ^ 2) * ((2 * 2 + 1) * oddHarmonic 2 + 1) -
        centralBinomPowSum 1 2 2 +
        2 * ∑ j ∈ Icc (1 : ℕ) 1,
          ((Nat.choose 2 (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
            centralBinomPowSum oddHarmonic (2 - j) 2 := by
  simpa using (centralBinomPowSum_oddHarmonic_recursion 2).2 2 (by omega)

/-- Positive test for the first clause of `sum_centralBinom_one_sub_oddHarmonic_eq_rStirling`
at `n = 2`, `r = 1`: both sides equal `1 / 2`. -/
example :
    ∑ k ∈ Icc (1 : ℕ) 2, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k : ℚ) ^ 1 * (k.centralBinom : ℚ) *
        (1 - oddHarmonic (k - 1)) = 1 / 2 := by
  have h := (sum_centralBinom_one_sub_oddHarmonic_eq_rStirling 2 1).1
  rw [h]
  simp only [Nat.min_eq_left (show 1 ≤ 2 by omega), Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  rw [show Nat.centralBinom 0 = 1 from rfl, show Nat.centralBinom 1 = 2 from rfl,
    show Nat.centralBinom 2 = 6 from rfl, show rStirlingSecond (1 + (2 - 0)) 2 (2 - 0) = 2 from rfl,
    show rStirlingSecond (1 + (2 - 1)) 2 (2 - 1) = 1 from rfl,
    show Nat.choose 2 0 = 1 from rfl, show Nat.choose 2 1 = 2 from rfl]
  norm_num [oddHarmonic_succ, oddHarmonic_zero]

/-- Positive test for the second clause of `sum_centralBinom_one_sub_oddHarmonic_eq_rStirling`
at `n = 2`: the unweighted sum equals `1 / 2`. -/
example :
    ∑ k ∈ Icc (1 : ℕ) 2, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k.centralBinom : ℚ) *
        (1 - oddHarmonic (k - 1)) = 1 / 2 := by
  have h := (sum_centralBinom_one_sub_oddHarmonic_eq_rStirling 2 0).2
  rw [h, show Nat.centralBinom 2 = 6 from rfl]
  norm_num [oddHarmonic_succ, oddHarmonic_zero]

/-- Negative boundary test for `sum_centralBinom_one_sub_oddHarmonic_eq_rStirling`:
truncating the right-hand sum from `range (min r n + 1)` to `range (min r n)` fails at
`n = 2`, `r = 1` (LHS is `1 / 2`, truncated RHS is `1`). -/
example :
    ∑ k ∈ Icc (1 : ℕ) 2, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k : ℚ) ^ 1 * (k.centralBinom : ℚ) *
        (1 - oddHarmonic (k - 1)) ≠
      (Nat.centralBinom 2 : ℚ) / 4 ^ 2 * ∑ k ∈ range (min 1 2),
        (-1) ^ k * k.factorial * (rStirlingSecond (1 + (2 - k)) 2 (2 - k) : ℚ) *
          (Nat.choose 2 k : ℚ) * 4 ^ k /
          (k.centralBinom : ℚ) * (oddHarmonic 2 - oddHarmonic k) := by
  have h := (sum_centralBinom_one_sub_oddHarmonic_eq_rStirling 2 1).1
  rw [h]
  simp only [Nat.min_eq_left (show 1 ≤ 2 by omega), Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  rw [show Nat.centralBinom 0 = 1 from rfl, show Nat.centralBinom 1 = 2 from rfl,
    show Nat.centralBinom 2 = 6 from rfl, show rStirlingSecond (1 + (2 - 0)) 2 (2 - 0) = 2 from rfl,
    show rStirlingSecond (1 + (2 - 1)) 2 (2 - 1) = 1 from rfl,
    show Nat.choose 2 0 = 1 from rfl, show Nat.choose 2 1 = 2 from rfl]
  norm_num [oddHarmonic_succ, oddHarmonic_zero]

end MathlibExtTest.Combinatorics.Enumerative.CentralBinomHarmonicSumsComplete
