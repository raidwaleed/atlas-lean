/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelfPowerEquationErdosProblem674
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the equation `x^x y^y = z^z`

* The set of solutions with `x, y, z > 1` is infinite, so for every finite set of triples there is a
  solution outside it.
* The numbers `x = 2^12 3^6`, `y = 2^8 3^8`, `z = 2^11 3^7` are a solution: the exponents of `2` and
  of `3` on the two sides agree.
* The condition `x > 1` matters: `x = 1` and `y = z` satisfy the equation for every `y`.
-/

open MathlibExt.NumberTheory.SelfPowerEquationErdosProblem674Wanted

example : {t : ℕ × ℕ × ℕ | 1 < t.1 ∧ 1 < t.2.1 ∧ 1 < t.2.2 ∧
    t.1 ^ t.1 * t.2.1 ^ t.2.1 = t.2.2 ^ t.2.2}.Infinite :=
  selfPowerEquationInfinitelyManySolutions_holds

example (S : Finset (ℕ × ℕ × ℕ)) : ∃ t ∉ S, 1 < t.1 ∧ 1 < t.2.1 ∧ 1 < t.2.2 ∧
    t.1 ^ t.1 * t.2.1 ^ t.2.1 = t.2.2 ^ t.2.2 := by
  have h : {t : ℕ × ℕ × ℕ | 1 < t.1 ∧ 1 < t.2.1 ∧ 1 < t.2.2 ∧
      t.1 ^ t.1 * t.2.1 ^ t.2.1 = t.2.2 ^ t.2.2}.Infinite :=
    selfPowerEquationInfinitelyManySolutions_holds
  obtain ⟨t, ht, hS⟩ := h.exists_notMem_finset S
  exact ⟨t, hS, ht⟩

example (x y z : ℕ) (hx : x = 2 ^ 12 * 3 ^ 6) (hy : y = 2 ^ 8 * 3 ^ 8) (hz : z = 2 ^ 11 * 3 ^ 7) :
    x ^ x * y ^ y = z ^ z := by
  have hpow (α β m : ℕ) : (2 ^ α * 3 ^ β) ^ m = 2 ^ (α * m) * 3 ^ (β * m) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have h₂ : 12 * x + 8 * y = 11 * z := by rw [hx, hy, hz]; norm_num
  have h₃ : 6 * x + 8 * y = 7 * z := by rw [hx, hy, hz]; norm_num
  calc x ^ x * y ^ y = (2 ^ 12 * 3 ^ 6) ^ x * (2 ^ 8 * 3 ^ 8) ^ y :=
        congrArg₂ (· * ·) (congrArg (· ^ x) hx) (congrArg (· ^ y) hy)
    _ = 2 ^ (12 * x + 8 * y) * 3 ^ (6 * x + 8 * y) := by
        rw [hpow, hpow, pow_add, pow_add, mul_mul_mul_comm]
    _ = (2 ^ 11 * 3 ^ 7) ^ z := by rw [h₂, h₃, hpow]
    _ = z ^ z := (congrArg (· ^ z) hz).symm

example (y : ℕ) : 1 ^ 1 * y ^ y = y ^ y := by simp
