/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FermatCongruenceTwinSophieGermainComplete
import Mathlib.Tactic.NormNum

/-! # Tests for `FermatCongruenceTwinSophieGermainComplete` -/

namespace MathlibExtTest.NumberTheory.FermatCongruenceTwinSophieGermainComplete

open MetaMathlibExt

/-- Positive test: `2 ^ 1 * 3 + 1 = 7` is not a Carmichael number. -/
example : ¬Nat.IsCarmichaelNumber (2 ^ 1 * 3 + 1) :=
  not_isCarmichaelNumber_two_pow_mul_prime_add_one 1 (by decide) ⟨1, rfl⟩

/-- Positive test: `2 ^ 3 * 7 + 1 = 57` (composite) is not a Carmichael number. -/
example : ¬Nat.IsCarmichaelNumber (2 ^ 3 * 7 + 1) :=
  not_isCarmichaelNumber_two_pow_mul_prime_add_one 3 (by decide) ⟨3, rfl⟩

/-- Positive test: `2 ^ 10 * 11 + 1 = 11265` (composite) is not a Carmichael number. -/
example : ¬Nat.IsCarmichaelNumber (2 ^ 10 * 11 + 1) :=
  not_isCarmichaelNumber_two_pow_mul_prime_add_one 10 (by decide) ⟨5, rfl⟩

/-- Genuine negative boundary test: dropping `hp : p.Prime` while keeping `Odd p` allows
`2 ^ 4 * 35 + 1 = 561`, the smallest Carmichael number. -/
example : Odd 35 ∧ ¬Nat.Prime 35 ∧ Nat.IsCarmichaelNumber (2 ^ 4 * 35 + 1) := by
  refine ⟨⟨17, rfl⟩, by decide, ?_⟩
  rw [show 2 ^ 4 * 35 + 1 = 561 by norm_num, Nat.isCarmichaelNumber_iff_korselt 561 (by norm_num)]
  refine ⟨?_, ?_, fun h => by rcases h.eq_one_or_self_of_dvd 3 ⟨187, rfl⟩ with h1 | h2 <;> omega⟩
  · intro x hx
    have hle : x ≤ 23 := by
      have : x * x ≤ 561 := Nat.le_of_dvd (by decide) hx
      nlinarith
    have hx1 : x = 1 := by
      interval_cases x <;> norm_num at hx
      rfl
    simp [hx1]
  · intro q hq hqdvd
    have hle : q ≤ 561 := Nat.le_of_dvd (by decide) hqdvd
    have hfac : 561 = 3 * (11 * 17) := by norm_num
    rw [hfac] at hqdvd
    rcases hq.dvd_mul.1 hqdvd with h3 | h187
    · have := (Nat.prime_three.eq_one_or_self_of_dvd q h3).resolve_left hq.ne_one
      subst this; decide
    · rcases hq.dvd_mul.1 h187 with h11 | h17
      · have := ((show Nat.Prime 11 by decide).eq_one_or_self_of_dvd q h11).resolve_left hq.ne_one
        subst this; decide
      · have := ((show Nat.Prime 17 by decide).eq_one_or_self_of_dvd q h17).resolve_left hq.ne_one
        subst this; decide

end MathlibExtTest.NumberTheory.FermatCongruenceTwinSophieGermainComplete
