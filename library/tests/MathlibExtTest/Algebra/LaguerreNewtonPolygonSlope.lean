/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.LaguerreNewtonPolygonSlope

/-!
# Tests for the edge of slope `1 / p` of the Newton polygon

* For `n = 8`, `r = 0` and `p = 5` the coefficients are `choose 8 j * j !`, and the minimum of
  `5 * v_5(b_j) - j` is attained at two different indices.
* In this case the values at `j = 3` and `j = 8` are both `-3`.
-/

@[expose] public section

namespace MathlibExtTest.Algebra.LaguerreNewtonPolygonSlope

open WantedExt.Algebra.LaguerreNewtonPolygonSlopeWanted

example :
    let b : ℕ → ℕ := fun j => Nat.choose 8 j * ∏ i ∈ Finset.range j, (0 + (i + 1))
    let P : Polynomial ℕ :=
      ∑ j ∈ Finset.range (8 + 1), Polynomial.C (b j) * Polynomial.X ^ (8 - j)
    let offset : ℕ → ℤ := fun j =>
      ((5 : ℕ) : ℤ) * (padicValNat 5 (P.coeff (8 - j)) : ℤ) - (j : ℤ)
    ∃ a c : ℕ, a < c ∧ c ≤ 8 ∧ offset a = offset c ∧ ∀ j : ℕ, j ≤ 8 → offset a ≤ offset j :=
  exists_edge_slope_one_div_prime 8 0 5 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by norm_num)

example : Nat.choose 8 3 * ∏ i ∈ Finset.range 3, (0 + (i + 1)) = 336 ∧
    Nat.choose 8 8 * ∏ i ∈ Finset.range 8, (0 + (i + 1)) = 40320 ∧ ¬ 5 ∣ 336 ∧ 5 ∣ 40320 ∧
    ¬ 5 ^ 2 ∣ 40320 := by
  decide

end MathlibExtTest.Algebra.LaguerreNewtonPolygonSlope
