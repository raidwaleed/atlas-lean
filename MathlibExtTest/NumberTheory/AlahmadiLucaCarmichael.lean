/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlahmadiLucaCarmichael
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime

/-! # Tests for `MathlibExt.NumberTheory.AlahmadiLucaCarmichael` -/

namespace MathlibExtTest.AlahmadiLucaCarmichael

open MetaMathlibExt

-- Positive tests applying `not_isCarmichaelNumber_two_pow_mul_prime_add_one` directly.
example : ¬Nat.IsCarmichaelNumber (2 ^ 0 * 3 + 1) :=
  not_isCarmichaelNumber_two_pow_mul_prime_add_one 0 (by norm_num) ⟨1, rfl⟩

example : ¬Nat.IsCarmichaelNumber (2 ^ 1 * 3 + 1) :=
  not_isCarmichaelNumber_two_pow_mul_prime_add_one 1 (by norm_num) ⟨1, rfl⟩

example : ¬Nat.IsCarmichaelNumber (2 ^ 4 * 7 + 1) :=
  not_isCarmichaelNumber_two_pow_mul_prime_add_one 4 (by norm_num) ⟨3, rfl⟩

-- `2 ^ 5 * 7 + 1 = 225 = 15 ^ 2` satisfies `(3 - 1) ∣ 224` and `(5 - 1) ∣ 224`,
-- yet is not a Carmichael number.
example : ¬Nat.IsCarmichaelNumber (2 ^ 5 * 7 + 1) :=
  not_isCarmichaelNumber_two_pow_mul_prime_add_one 5 (by norm_num) ⟨3, rfl⟩

-- Universal bound over all exponents `n` for fixed odd primes.
example (n : ℕ) : ¬Nat.IsCarmichaelNumber (2 ^ n * 3 + 1) :=
  not_isCarmichaelNumber_two_pow_mul_prime_add_one n (by norm_num) ⟨1, rfl⟩

example (n : ℕ) : ¬Nat.IsCarmichaelNumber (2 ^ n * 11 + 1) :=
  not_isCarmichaelNumber_two_pow_mul_prime_add_one n (by norm_num) ⟨5, rfl⟩

-- Contrapositive application: any odd `k` yielding a Carmichael number `2 ^ n * k + 1`
-- must be composite.
example {n k : ℕ} (hodd : Odd k) (hCarm : Nat.IsCarmichaelNumber (2 ^ n * k + 1)) :
    ¬k.Prime :=
  fun hk ↦ not_isCarmichaelNumber_two_pow_mul_prime_add_one n hk hodd hCarm

-- Negative / hypothesis-necessity test: dropping `hp : p.Prime` fails because
-- `561 = 2 ^ 4 * 35 + 1` is a Carmichael number with `Odd 35` and `¬Nat.Prime 35`.
example : Odd 35 ∧ ¬Nat.Prime 35 ∧ Nat.IsCarmichaelNumber (2 ^ 4 * 35 + 1) := by
  refine ⟨⟨17, rfl⟩, by norm_num, ?_⟩
  have h561 : (1 : ℕ) < 561 := by norm_num
  rw [show (2 ^ 4 * 35 + 1 : ℕ) = 561 by norm_num, Nat.isCarmichaelNumber_iff_korselt 561 h561]
  refine ⟨?_, ?_, by norm_num⟩
  · have h : (561 : ℕ) = 3 * (11 * 17) := by norm_num
    rw [h]
    have h3 : Squarefree (3 : ℕ) := Irreducible.squarefree (by norm_num : Nat.Prime 3)
    have h11 : Squarefree (11 : ℕ) := Irreducible.squarefree (by norm_num : Nat.Prime 11)
    have h17 : Squarefree (17 : ℕ) := Irreducible.squarefree (by norm_num : Nat.Prime 17)
    have hSF11_17 : Squarefree (11 * 17) :=
      (Nat.squarefree_mul (by norm_num : Nat.Coprime 11 17)).mpr ⟨h11, h17⟩
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 (11 * 17))).mpr ⟨h3, hSF11_17⟩
  · intro p hp hpdvd
    have h561eq : (561 : ℕ) = 3 * 11 * 17 := by norm_num
    rw [h561eq] at hpdvd
    have h1 : p ∣ 3 * (11 * 17) := by rwa [mul_assoc] at hpdvd
    rcases hp.dvd_mul.mp h1 with h3 | h3
    · have hEq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp h3
      rw [hEq]
      norm_num
    · rcases hp.dvd_mul.mp h3 with h11 | h17
      · have hEq : p = 11 :=
          (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).mp h11
        rw [hEq]
        norm_num
      · have hEq : p = 17 :=
          (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).mp h17
        rw [hEq]
        norm_num

end MathlibExtTest.AlahmadiLucaCarmichael
