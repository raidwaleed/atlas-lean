/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumComplete

namespace MetaMathlibExt

-- Positive test for `weightedDavenport_squareSet_even_twoValuation_lowerBound`:
-- For `n = 12 = 2^2 * 3`, `v_2(12) = 2` is even and `≥ 2`, giving `D_{S(12)} ≥ 3`.
example : 3 ≤ weightedDavenport (zmodWeightReps (squareSet 12)) (ZMod 12) := by
  have hv : (12 : ℕ).factorization 2 = 2 := by
    have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by decide
    rw [h12, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.Prime.factorization (by decide : Nat.Prime 3), Finsupp.single_eq_of_ne (by decide)]
    rfl
  exact weightedDavenport_squareSet_even_twoValuation_lowerBound 12 (by decide)
    (by rw [hv]; exact ⟨1, rfl⟩) (by omega)

-- Positive test for `weightedConsecutiveConstant_squareSet_largePrimePower_le_five`:
-- For `p = 7` and `r = 4`, `C_{S(7^4)} ≤ 5`.
example : weightedConsecutiveConstant (7 ^ 4) (squareSet (7 ^ 4)) ≤ 5 :=
  weightedConsecutiveConstant_squareSet_largePrimePower_le_five 7 4
    (by decide) (by decide) ⟨2, rfl⟩ (by decide)

-- Positive test for `weightedConsecutiveConstant_squareSet_fivePower_le_seven`:
-- For `r = 4`, `C_{S(5^4)} ≤ 7`.
example : weightedConsecutiveConstant (5 ^ 4) (squareSet (5 ^ 4)) ≤ 7 :=
  weightedConsecutiveConstant_squareSet_fivePower_le_seven 4 ⟨2, rfl⟩ (by decide)

-- Positive test for `weightedConsecutiveConstant_squareSet_square_divisible_fiveFourth`:
-- For `n = 5625 = 75^2` (divisible by `5^4 = 625`), `C_{S(5625)} ≤ 7`.
example : weightedConsecutiveConstant 5625 (squareSet 5625) ≤ 7 :=
  weightedConsecutiveConstant_squareSet_square_divisible_fiveFourth 5625
    (by decide) ⟨75, by decide⟩ (by decide)

-- Positive test for `weightedConsecutiveConstant_squareSet_square_oddSquarefree`:
-- For `m = 15` (odd squarefree) and `n = 225 = 15^2`, `C_{S(225)} = 9`.
example :
    (weightedConsecutiveDefiningSet 225 (squareSet 225)).Nonempty ∧
      weightedConsecutiveConstant 225 (squareSet 225) = 9 := by
  have hsf : Squarefree (15 : ℕ) := by
    intro x hx
    rcases hx with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by cases k <;> simp_all
    have hlt : x < 4 := by nlinarith
    have hx1 : x = 1 := by
      have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    subst hx1
    exact isUnit_one
  exact weightedConsecutiveConstant_squareSet_square_oddSquarefree 225 15
    (by decide) (by decide) ⟨7, by decide⟩ hsf

-- Negative boundary test for `weightedConsecutiveConstant_squareSet_square_oddSquarefree`:
-- Dropping `hmSquarefree` at `m = 25`, `n = 625 = 25^2` keeps every other hypothesis
-- (`2 ≤ 625`, `625 = 25^2`, `Odd 25`), yet `C_{S(625)} ≤ 7 ≠ 9`.
example : weightedConsecutiveConstant 625 (squareSet 625) ≠ 9 := by
  have hle : weightedConsecutiveConstant 625 (squareSet 625) ≤ 7 :=
    weightedConsecutiveConstant_squareSet_fivePower_le_seven 4 ⟨2, rfl⟩ (by decide)
  omega

end MetaMathlibExt
