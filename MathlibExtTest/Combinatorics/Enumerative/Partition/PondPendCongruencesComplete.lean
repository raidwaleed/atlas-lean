/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesComplete
import Mathlib.Tactic.Ring

/-!
# Tests for POND and PEND partition congruences and dissections

Positive tests exercise all nine public theorems promoted from `PondPendCongruencesWanted` at
nonzero parameters. A negative boundary test verifies that `pendCount_infinite_family` fails at
`α = 0, n = 0` where the hypothesis `1 ≤ α` is violated (`pendCount 2 = 1 ≢ 0 [MOD 3]`).

## References

James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace PondPendCongruencesComplete

open MetaMathlibExt PowerSeries

local notation "𝔣" => qEulerProduct

/-! ### Positive tests for all nine promoted theorems -/

example : pondCount 44 ≡ pondCount 5 [MOD 3] := by
  simpa using pondCount_internal_congruence 1

example : pendCount 37 ≡ pendCount 4 [MOD 3] := by
  simpa using pendCount_internal_congruence 1

example : pendCount 415 ≡ 0 [MOD 3] := by
  simpa using pendCount_infinite_family 2 1 (by decide)

example :
    coeff 2 (𝔣 2 * 𝔣 3 ^ 4 * 𝔣 9 ^ 3 * 𝔣 12 ^ 4 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3) =
      coeff 2
        (𝔣 1 * 𝔣 3 ^ 2 * 𝔣 4 * 𝔣 12 ^ 2 * 𝔣 18 ^ 12
        + X * 𝔣 1 * 𝔣 3 * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 12 * 𝔣 18 ^ 6 * 𝔣 36 ^ 3
        + X ^ 2 * 𝔣 1 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 9 ^ 6 * 𝔣 36 ^ 6) :=
  congrArg (coeff 2) f2_div_f1_f4_dissection

example :
    coeff 4 (𝔣 3 ^ 6 * 𝔣 6 ^ 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3) =
      coeff 4
        (𝔣 1 * 𝔣 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 12
        + X * 𝔣 1 * 𝔣 2 * 𝔣 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 9 * 𝔣 18 ^ 3
        + 3 * X ^ 2 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 6
        - 2 * X ^ 3 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 3 * 𝔣 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 9
        + 4 * X ^ 4 * 𝔣 1 * 𝔣 2 * 𝔣 3 ^ 4 * 𝔣 18 ^ 12) :=
  congrArg (coeff 4) one_div_f1_f2_dissection

example :
    coeff 2 (𝔣 2 * 𝔣 3 ^ 8 * 𝔣 18 ^ 3) =
      coeff 2
        (𝔣 1 ^ 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 6
        + 2 * X * 𝔣 1 ^ 2 * 𝔣 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3
        + 4 * X ^ 2 * 𝔣 1 ^ 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 * 𝔣 18 ^ 6) :=
  congrArg (coeff 2) f2_div_f1_sq_dissection

example :
    coeff 2 (𝔣 3 ^ 4 * 𝔣 4 * 𝔣 18 ^ 2 * 𝔣 36 ^ 2) =
      coeff 2
        (𝔣 1 * 𝔣 3 * 𝔣 12 * 𝔣 18 ^ 6
        + X * 𝔣 1 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 36 ^ 3
        + 2 * X ^ 2 * 𝔣 1 * 𝔣 3 * 𝔣 6 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3) :=
  congrArg (coeff 2) f4_div_f1_dissection

example :
    𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12 =
      𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2 + X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4 := by
  have h := f3_cube_div_f1_sub
  linear_combination h

example :
    coeff 4 (𝔣 2 ^ 2 * 𝔣 3 * 𝔣 12 * (PowerSeries.mk fun n => (pondCount n : ℤ))) =
      coeff 4 (𝔣 4 * 𝔣 6 ^ 2) :=
  congrArg (coeff 4) pondCount_generatingFunction

/-! ### Negative boundary test -/

/-- At `α = 0, n = 0`, the hypothesis `1 ≤ α` of `pendCount_infinite_family` fails and the
congruence itself is false: the index is `(17 * 3^0 - 1) / 8 = 2` and `pendCount 2 = 1`. -/
example : ¬ (pendCount (3 ^ (2 * 0 + 1) * 0 + (17 * 3 ^ (2 * 0) - 1) / 8) ≡ 0 [MOD 3]) := by
  have hidx : 3 ^ (2 * 0 + 1) * 0 + (17 * 3 ^ (2 * 0) - 1) / 8 = 2 := by decide
  rw [hidx]
  have h0 (k : ℕ) (hk : 1 ≤ k) : coeff 0 (𝔣 k) = 1 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct hk]
  have h1_1 : coeff 1 (𝔣 1) = -1 := by
    rw [qEulerProduct_one]
    simpa [pentagonal_def] using (coeff_pentagonalSeries_pentagonal (R := ℤ) (1 : ℤ))
  have h1_ge (k : ℕ) (hk : 2 ≤ k) : coeff 1 (𝔣 k) = 0 := by
    rw [qEulerProduct_eq_expand k (by omega), coeff_expand_of_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have h2_1 : coeff 2 (𝔣 1) = -1 := by
    rw [qEulerProduct_one]
    simpa [pentagonal_def] using (coeff_pentagonalSeries_pentagonal (R := ℤ) (-1 : ℤ))
  have h2_2 : coeff 2 (𝔣 2) = -1 := by
    rw [qEulerProduct_eq_expand 2 (by decide)]
    have h := coeff_expand_mul 2 (by decide) (pentagonalSeries ℤ) 1
    rw [mul_one] at h
    rw [h]
    simpa [pentagonal_def] using (coeff_pentagonalSeries_pentagonal (R := ℤ) (1 : ℤ))
  have h2_ge (k : ℕ) (hk : 3 ≤ k) : coeff 2 (𝔣 k) = 0 := by
    rw [qEulerProduct_eq_expand k (by omega), coeff_expand_of_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hc1 := congrArg (coeff 1) pendCount_generatingFunction
  have hc2 := congrArg (coeff 2) pendCount_generatingFunction
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, coeff_mk, h0 1 (by decide), h0 2 (by decide), h0 4 (by decide),
    h0 6 (by decide), h0 12 (by decide), h1_1, h1_ge 2 (by decide), h1_ge 4 (by decide),
    h1_ge 6 (by decide), h1_ge 12 (by decide), h2_1, h2_2, h2_ge 4 (by decide),
    h2_ge 6 (by decide), h2_ge 12 (by decide), pendCount_zero] at hc1 hc2
  norm_num at hc1 hc2
  have hp2 : pendCount 2 = 1 := by omega
  rw [hp2]
  decide

end PondPendCongruencesComplete
end MathlibExtTest.Combinatorics.Enumerative.Partition
