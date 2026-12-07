/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Int.Basic
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqComplete

/-!
# Tests for integer group determinants of `C₄ × C₄`
-/

namespace MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqComplete

open MetaMathlibExt

-- Positive test for `c4Sq_notation_single` and `mem_c4SqExceptionalSet_1625`.
example : c4SqBeta (Pi.single (0, 0) 1) = 1 ∧ (1625 : ℤ) ∈ c4SqExceptionalSet :=
  ⟨c4Sq_notation_single.2.2.2.1, mem_c4SqExceptionalSet_1625⟩

-- Positive test for `c4Sq_integerGroupDeterminants_two_pow_fifteen`:
-- `2^15 * 5 * 3` and `2^15 * 13 * 1` lie in `S(C₄²)`.
example : 2 ^ 15 * 5 * (2 * 1 + 1) ∈ integerGroupDeterminants (Fin 4 × Fin 4) ∧
    2 ^ 15 * 13 * (2 * 0 + 1) ∈ integerGroupDeterminants (Fin 4 × Fin 4) :=
  ⟨c4Sq_integerGroupDeterminants_two_pow_fifteen 1 5 five_thirteen_mem_primesFiveModEight.1,
    c4Sq_integerGroupDeterminants_two_pow_fifteen 0 13 five_thirteen_mem_primesFiveModEight.2⟩

-- Positive test for `even_mem_integerGroupDeterminants_c4Sq`:
-- `2^15 * 5 ∈ S(C₄²)` is even, divisible by `2^15`, and factors as `2^15 * p * (2m + 1)`.
example : (2 : ℤ) ^ 15 ∣ 2 ^ 15 * 5 ∧
    ∃ p ∈ primesFiveModEight, ∃ m : ℤ, 2 ^ 15 * 5 = 2 ^ 15 * p * (2 * m + 1) := by
  have hmem : (2 ^ 15 * 5 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
    simpa using c4Sq_integerGroupDeterminants_two_pow_fifteen 0 5
      five_thirteen_mem_primesFiveModEight.1
  have h := even_mem_integerGroupDeterminants_c4Sq hmem
  exact ⟨h.1 ⟨2 ^ 14 * 5, by norm_num⟩, h.2 ⟨2, by norm_num⟩⟩

-- Positive test for `c4Sq_integerGroupDeterminants_four_factor_members`:
-- `l = m = n = 2` gives `29, 37 ∈ P`, yielding all four products in `S(C₄²)`.
example :
    (16 * 1 - 3) * (16 * 2 + 5) * (16 * 2 - 3) * (16 * 2 - 3) ∈
      integerGroupDeterminants (Fin 4 × Fin 4) := by
  have h29 : (16 * 2 - 3 : ℤ) ∈ primesFiveModEight :=
    ⟨by norm_num, Int.prime_iff_natAbs_prime.2 (by decide), by norm_num⟩
  have h37 : (16 * 2 + 5 : ℤ) ∈ primesFiveModEight :=
    ⟨by norm_num, Int.prime_iff_natAbs_prime.2 (by decide), by norm_num⟩
  exact (c4Sq_integerGroupDeterminants_four_factor_members 1 2 2 2 h29 h37 h29 h37 h29 h37).1

-- Positive test for `integerGroupDeterminants_c4Sq`:
-- `17`, `1625`, and `2^16 * 3` all lie in `S(C₄²)`.
example : (17 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) ∧
    (1625 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) ∧
    (2 ^ 16 * 3 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  rw [integerGroupDeterminants_c4Sq.2]
  exact ⟨Or.inl (Or.inl (Or.inl ⟨1, by norm_num⟩)),
    Or.inr mem_c4SqExceptionalSet_1625,
    Or.inl (Or.inr ⟨3, by norm_num⟩)⟩

-- Negative boundary test 1: `2^15` is divisible by `2^15` (so the first condition holds),
-- but `2^15 = 2^15 * 1` has no prime factor `p ∈ P`, so `2^15 ∉ S(C₄²)`.
example : (2 ^ 15 : ℤ) ∉ integerGroupDeterminants (Fin 4 × Fin 4) := by
  intro hmem
  obtain ⟨p, ⟨hp_pos, _, hp_mod⟩, m, hm⟩ :=
    (even_mem_integerGroupDeterminants_c4Sq hmem).2 ⟨0, by norm_num⟩
  have h1 : p * (2 * m + 1) = 1 := by
    have hpow : (2 : ℤ) ^ 15 ≠ 0 := by norm_num
    apply mul_left_cancel₀ hpow
    linarith
  have hdvd : p ∣ 1 := ⟨2 * m + 1, h1.symm⟩
  have hle : p ≤ 1 := Int.le_of_dvd (by decide) hdvd
  omega

-- Negative boundary test 2: `9 = 16 * 1 - 7` lies in `{16m - 7}` (the superset of `A`),
-- but `9 ∉ S(C₄²)`.
example : (9 : ℤ) ∉ integerGroupDeterminants (Fin 4 × Fin 4) := by
  rw [integerGroupDeterminants_c4Sq.2]
  rintro (((⟨m, hm⟩ | ⟨p, _, m, hm⟩) | ⟨m, hm⟩) |
    ⟨k, l, m, n, ⟨hl_pos, hl_prime, hl_mod⟩, _, _, _, h9⟩)
  · omega
  · have : (2 : ℤ) ∣ 9 := ⟨2 ^ 14 * p * (2 * m + 1), by rw [hm]; ring⟩
    omega
  · omega
  · have hdvd : (8 * l - 3 : ℤ) ∣ 3 * 3 :=
      ⟨(8 * k - 3) * (8 * m - 3) * (8 * n - 3), by linarith⟩
    have hdvd3 : (8 * l - 3 : ℤ) ∣ 3 := (hl_prime.dvd_mul.mp hdvd).elim id id
    have hle3 : 8 * l - 3 ≤ 3 := Int.le_of_dvd (by decide) hdvd3
    omega

end MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqComplete
