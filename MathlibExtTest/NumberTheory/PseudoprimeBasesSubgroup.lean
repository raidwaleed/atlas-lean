/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PseudoprimeBasesSubgroup
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.NormNum.Prime

/-! # Tests for `MathlibExt.NumberTheory.PseudoprimeBasesSubgroup` -/

namespace MathlibExtTest.PseudoprimeBasesSubgroup

open MetaMathlibExt

-- Positive test: `21 = 3 * 7` has prime divisor `3 ≡ 3 [MOD 4]`, so strong bases form a subgroup.
example : ∃ H : Subgroup (ZMod 21)ˣ,
    ∀ u : (ZMod 21)ˣ, u ∈ H ↔ IsStrongPseudoprime 21 (u : ZMod 21) := by
  have hcomp : ¬Nat.Prime 21 := by
    rw [show (21 : ℕ) = 3 * 7 from rfl]
    exact Nat.not_prime_mul (by decide) (by decide)
  have htfae := strongPseudoprime_bases_subgroup_tfae (n := 21) (by decide) hcomp (by decide)
  dsimp only at htfae
  have hcond : (∃ p : ℕ, p.Prime ∧ p ∣ 21 ∧ p % 4 = 3) ∨ IsPrimePow 21 :=
    Or.inl ⟨3, by norm_num, by decide, by decide⟩
  exact (htfae.out 4 1).mp hcond

-- Positive test: for `21`, the strong pseudoprime base count divides the Fermat base count.
example : {b : ℕ | 1 ≤ b ∧ b < 21 ∧ IsStrongPseudoprime 21 b}.ncard ∣
    {b : ℕ | 1 ≤ b ∧ b < 21 ∧ Nat.FermatPsp 21 b}.ncard := by
  have hcomp : ¬Nat.Prime 21 := by
    rw [show (21 : ℕ) = 3 * 7 from rfl]
    exact Nat.not_prime_mul (by decide) (by decide)
  have htfae := strongPseudoprime_bases_subgroup_tfae (n := 21) (by decide) hcomp (by decide)
  dsimp only at htfae
  have hcond : (∃ p : ℕ, p.Prime ∧ p ∣ 21 ∧ p % 4 = 3) ∨ IsPrimePow 21 :=
    Or.inl ⟨3, by norm_num, by decide, by decide⟩
  exact (htfae.out 4 2).mp hcond

-- Positive test: `9 = 3 ^ 2` is an odd prime power, so strong bases form a subgroup.
example : ∃ H : Subgroup (ZMod 9)ˣ,
    ∀ u : (ZMod 9)ˣ, u ∈ H ↔ IsStrongPseudoprime 9 (u : ZMod 9) := by
  have hcomp : ¬Nat.Prime 9 := by
    rw [show (9 : ℕ) = 3 * 3 from rfl]
    exact Nat.not_prime_mul (by decide) (by decide)
  have htfae := strongPseudoprime_bases_subgroup_tfae (n := 9) (by decide) hcomp (by decide)
  dsimp only at htfae
  have hpp : IsPrimePow 9 := (isPrimePow_nat_iff 9).mpr ⟨3, 2, by norm_num, by decide, by decide⟩
  exact (htfae.out 4 1).mp (Or.inr hpp)

-- Negative test: `65 = 5 * 13` has no prime divisor `≡ 3 [MOD 4]` and is not a prime power,
-- so neither the subgroup property nor count divisibility holds.
private theorem not_cond_65 :
    ¬((∃ p : ℕ, p.Prime ∧ p ∣ 65 ∧ p % 4 = 3) ∨ IsPrimePow 65) := by
  rintro (⟨p, hp, hdvd, hmod⟩ | hpp)
  · have hmul : p ∣ 5 * 13 := hdvd
    rcases hp.dvd_mul.mp hmul with h5 | h13
    · rcases (Nat.dvd_prime (by norm_num)).mp h5 with rfl | rfl <;> omega
    · rcases (Nat.dvd_prime (by norm_num)).mp h13 with rfl | rfl <;> omega
  · obtain ⟨p, -, hp_uniq⟩ := isPrimePow_iff_unique_prime_dvd.mp hpp
    have h5 : 5 = p := hp_uniq 5 ⟨by norm_num, by decide⟩
    have h13 : 13 = p := hp_uniq 13 ⟨by norm_num, by decide⟩
    omega

example : ¬∃ H : Subgroup (ZMod 65)ˣ,
    ∀ u : (ZMod 65)ˣ, u ∈ H ↔ IsStrongPseudoprime 65 (u : ZMod 65) := by
  have hcomp : ¬Nat.Prime 65 := by
    rw [show (65 : ℕ) = 5 * 13 from rfl]
    exact Nat.not_prime_mul (by decide) (by decide)
  have htfae := strongPseudoprime_bases_subgroup_tfae (n := 65) (by decide) hcomp (by decide)
  dsimp only at htfae
  exact fun h => not_cond_65 ((htfae.out 1 4).mp h)

example : ¬({b : ℕ | 1 ≤ b ∧ b < 65 ∧ IsStrongPseudoprime 65 b}.ncard ∣
    {b : ℕ | 1 ≤ b ∧ b < 65 ∧ Nat.FermatPsp 65 b}.ncard) := by
  have hcomp : ¬Nat.Prime 65 := by
    rw [show (65 : ℕ) = 5 * 13 from rfl]
    exact Nat.not_prime_mul (by decide) (by decide)
  have htfae := strongPseudoprime_bases_subgroup_tfae (n := 65) (by decide) hcomp (by decide)
  dsimp only at htfae
  exact fun h => not_cond_65 ((htfae.out 2 4).mp h)

end MathlibExtTest.PseudoprimeBasesSubgroup
