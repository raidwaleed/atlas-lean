/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsMemPrimitiveSumOfSixteenPowLt

/-! # Tests for `MetaMathlibExt.mem_primitiveSum_of_sixteen_pow_lt` -/

open MetaMathlibExt

example (L : Type) [Field L] [Fintype L] (hL : Fintype.card L = 17 ^ 1) :
    ∃ α : L, IsPrimitiveRoot α (Fintype.card L - 1) ∧
      IsPrimitiveRoot (α + α⁻¹) (Fintype.card L - 1) := by
  have hpf : (17 ^ 1 - 1).primeFactors ⊆ {2} := by
    intro p hp
    have ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hd2 : p ∣ 2 ^ 4 := by simpa using hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp
      (hp'.dvd_of_dvd_pow hd2))
  have hc : (17 ^ 1 - 1).primeFactors.card ≤ 1 := by
    calc (17 ^ 1 - 1).primeFactors.card ≤ ({2} : Finset ℕ).card := Finset.card_le_card hpf
      _ = 1 := by decide
  have h16 : 16 ^ (17 ^ 1 - 1).primeFactors.card < 17 ^ 1 := by
    calc 16 ^ (17 ^ 1 - 1).primeFactors.card ≤ 16 ^ 1 := Nat.pow_le_pow_right (by omega) hc
      _ < 17 ^ 1 := by decide
  exact mem_primitiveSum_of_sixteen_pow_lt (q := 17) (n := 1) (by decide) (by decide) h16 L hL

example (L : Type) [Field L] [Fintype L] (hL : Fintype.card L = 2 ^ 5) :
    ∃ α : L, IsPrimitiveRoot α (Fintype.card L - 1) ∧
      IsPrimitiveRoot (α + α⁻¹) (Fintype.card L - 1) := by
  have hpf : (2 ^ 5 - 1).primeFactors ⊆ {31} := by
    intro p hp
    have ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hd31 : p ∣ 31 := by simpa using hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp' (by decide)).mp hd31)
  have hc : (2 ^ 5 - 1).primeFactors.card ≤ 1 := by
    calc (2 ^ 5 - 1).primeFactors.card ≤ ({31} : Finset ℕ).card := Finset.card_le_card hpf
      _ = 1 := by decide
  have h16 : 16 ^ (2 ^ 5 - 1).primeFactors.card < 2 ^ 5 := by
    calc 16 ^ (2 ^ 5 - 1).primeFactors.card ≤ 16 ^ 1 := Nat.pow_le_pow_right (by omega) hc
      _ < 2 ^ 5 := by decide
  exact mem_primitiveSum_of_sixteen_pow_lt (q := 2) (n := 5) (by decide) (by decide) h16 L hL
