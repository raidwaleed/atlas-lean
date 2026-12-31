/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PerfectPowerDecomposition
import Mathlib.Data.Nat.Prime.Basic

-- At the lower endpoint, the exponent is less than two.
example : ¬ ∃ d b : ℕ, 2 ≤ d ∧ 2 ≤ b ∧ d ^ b = 2 := by
  obtain ⟨a, i, ha, _, _, hai, _, hiff⟩ :=
    Nat.existsUnique_pow_with_nonPerfectPower_base (n := 2) le_rfl
  have hlt : i < a ^ i := Nat.lt_pow_self ha
  rw [hai] at hlt
  exact fun h => hlt.not_ge (hiff.mp h)

-- Although 64 is both a square and a cube, only the sixth power has an admissible base.
example {a i : ℕ} (ha : 2 ≤ a) (hi : 1 ≤ i)
    (hna : ¬ ∃ d b : ℕ, 2 ≤ d ∧ 2 ≤ b ∧ d ^ b = a) (hai : a ^ i = 64) :
    a = 2 ∧ i = 6 := by
  obtain ⟨x, j, _, _, _, _, huniq, _⟩ :=
    Nat.existsUnique_pow_with_nonPerfectPower_base (n := 64) (by decide)
  have htwo : ¬ ∃ d b : ℕ, 2 ≤ d ∧ 2 ≤ b ∧ d ^ b = 2 := by
    rintro ⟨d, b, _, hb, hdb⟩
    exact Nat.Prime.not_prime_pow hb (hdb.symm ▸ Nat.prime_two)
  obtain ⟨rfl, rfl⟩ := huniq 2 6 le_rfl (by decide) htwo (by decide)
  exact huniq a i ha hi hna hai
