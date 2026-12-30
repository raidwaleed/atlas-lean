/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OeisA79727CentralBinomialCubeHalfSquareCongruenceHolds

/-!
# Concrete cases of Bala's half-square congruence for OEIS A079727

The examples specialize
`MathlibExt.NumberTheory.OeisA79727Wanted.central_binomial_cube_half_square_congruence_holds`
to one prime in each residue class 3, 5 and 6 modulo 7, and the corollary `sq_dvd_not_cube_dvd`
derives that `p²` divides `a((p² − 1)/2)` while `p³` does not.
-/

namespace MathlibExtTest.NumberTheory.OeisA79727CentralBinomialCubeHalfSquareCongruenceHolds

open MathlibExt.NumberTheory.OeisA79727Wanted MathlibExt.NumberTheory.OeisA3625Wanted

-- `p = 3 ≡ 3 (mod 7)`: `a(4) ≡ 9 (mod 81)`.
example : Nat.ModEq (3 ^ 4) (centralBinomialCubeSum 4) 9 :=
  central_binomial_cube_half_square_congruence_holds 3 ⟨Nat.prime_three, by decide⟩

-- `p = 5 ≡ 5 (mod 7)`: `a(12) ≡ 25 (mod 625)`.
example : Nat.ModEq (5 ^ 4) (centralBinomialCubeSum 12) 25 :=
  central_binomial_cube_half_square_congruence_holds 5 ⟨Nat.prime_five, by decide⟩

-- `p = 13 ≡ 6 (mod 7)`: `a(84) ≡ 169 (mod 13⁴)`.
example : Nat.ModEq (13 ^ 4) (centralBinomialCubeSum 84) 169 :=
  central_binomial_cube_half_square_congruence_holds 13 ⟨by decide, by decide⟩

/-- For every prime `p ≡ 3, 5, 6 (mod 7)`, `p²` divides `a((p² − 1)/2)` and `p³` does not. -/
public theorem sq_dvd_not_cube_dvd (p : ℕ) (hp : IsPrimeThreeFiveSixModSeven p) :
    p ^ 2 ∣ centralBinomialCubeSum ((p ^ 2 - 1) / 2) ∧
      ¬ p ^ 3 ∣ centralBinomialCubeSum ((p ^ 2 - 1) / 2) := by
  have h := central_binomial_cube_half_square_congruence_holds p hp
  have h2 : 2 ≤ p := hp.1.two_le
  constructor
  · have h' := (h.of_dvd (pow_dvd_pow p (by omega : 2 ≤ 4)))
    exact (Nat.modEq_zero_iff_dvd.mp (h'.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)))
  · intro h3
    have h' := (h.of_dvd (pow_dvd_pow p (by omega : 3 ≤ 4))).symm
    have h4 : p ^ 3 ∣ p ^ 2 := Nat.modEq_zero_iff_dvd.mp (h'.trans (Nat.modEq_zero_iff_dvd.mpr h3))
    have h5 := Nat.le_of_dvd (Nat.pow_pos (by omega)) h4
    have h6 : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right h2 (by omega)
    omega

-- The corollary at `p = 5`: `25 ∣ a(12)` but `125 ∤ a(12)`.
example : 25 ∣ centralBinomialCubeSum 12 ∧ ¬ 125 ∣ centralBinomialCubeSum 12 :=
  sq_dvd_not_cube_dvd 5 ⟨Nat.prime_five, by decide⟩

end MathlibExtTest.NumberTheory.OeisA79727CentralBinomialCubeHalfSquareCongruenceHolds
