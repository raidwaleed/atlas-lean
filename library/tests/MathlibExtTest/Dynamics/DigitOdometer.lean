/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.DigitOdometer
import Mathlib.Tactic.NormNum

/-! # Tests for the digit odometer -/

open MathlibExt MeasureTheory

-- An unending carry resets every digit, not just the first one.
example : digitAddOne (fun _ => (2 : Fin 3)) = fun _ => 0 := by
  funext i
  simp [digitAddOne]

-- The carry stops at the second digit; the third digit is unchanged.
example : let x : ℕ → Fin 3 := fun i => if i = 1 then 0 else 2
    digitAddOne x 0 = 0 ∧ digitAddOne x 1 = 1 ∧ digitAddOne x 2 = 2 := by
  decide

example (x : ℕ → Fin 3) : (digitPrefix 0 x).val = 0 ∧
    Nat.ModEq 9 (digitPrefix 2 (digitAddOne x)).val ((digitPrefix 2 x).val + 1) := by
  obtain ⟨-, he, -, hc⟩ := continuous_carry_add_prefix 3 (by decide)
  exact ⟨he x, hc x 2⟩

-- The two signed representatives differ by one and use different denominators.
example : digitCharacter (b := 2) (-1) 1 = digitCharacter 2 2 := by
  apply (prefix_character_add_one 2 (by decide)).1
  exact ⟨-1, by norm_num⟩

-- The last ternary word of length two has the same mass as every other word.
example : (digitLaw 3).real {x | digitPrefix 2 x = 8} = (9 : ℝ)⁻¹ := by
  obtain ⟨hp, h⟩ := measurePreserving_iff_uniform_prefixes 3 (by decide)
  obtain ⟨hi, hm⟩ := h _ hp
  exact (hm.mp (hi.mpr rfl) 2 8).trans (by norm_num)

-- The empty prefix has one basis vector. There are already nine at the second ternary level.
example : {r : DigitFrequency 3 | r.val ^ (3 ^ 0 : ℕ) = 1}.ncard = 1 ∧
    {r : DigitFrequency 3 | r.val ^ (3 ^ 2 : ℕ) = 1}.ncard = 9 := by
  obtain ⟨χ, hχ⟩ := orthonormal_prefix_characters_dense 3 (by decide)
  have levels := hχ.2.2.2.2
  exact ⟨(levels 0).1, (levels 2).1⟩
