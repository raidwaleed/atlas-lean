/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplit23Residues
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSieveLocal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField
open NumberField

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSplit

private instance : Fact (Nat.Prime 139) := ⟨by decide⟩

private lemma root64 : IsPrimitiveRoot (64 : ZMod 139) 23 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  refine ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp
    (orderOf_dvd_iff_pow_eq_one.mpr (by decide))).resolve_left ?_
  rw [orderOf_eq_one_iff]
  decide

-- Test the first five successive squares of 64; 63 is its inverse modulo 139.
private def fails (x a b : ZMod 139) (j k : ℕ) : Bool :=
  let A := (x - 64 ^ (2 ^ k)) * b ^ j
  let B := (x - 63 ^ (2 ^ k)) * a ^ j
  decide (A ≠ 0 ∧ B ≠ 0 ∧ A ^ 46 ≠ B ^ 46)

private lemma witness {x a b : ZMod 139} (hs : a + b = 3) (hp : a * b = 8)
    {j : ℕ} (hj : j = 1 ∨ j = 2) : ∃ k : Fin 5, fails x a b j k.val = true := by
  have h : (a - 18) * (a - 124) = 0 := by
    have h1 : (18 : ZMod 139) + 124 = 3 := by decide
    have h2 : (18 : ZMod 139) * 124 = 8 := by decide
    linear_combination a * hs - hp - a * h1 + h2
  have hab : (a = 18 ∧ b = 124) ∨ (a = 124 ∧ b = 18) := by
    rcases mul_eq_zero.mp h with h | h <;> rw [sub_eq_zero] at h <;> subst a
    · exact .inl ⟨rfl, add_left_cancel (hs.trans (by decide : (3 : ZMod 139) = 18 + 124))⟩
    · exact .inr ⟨rfl, add_left_cancel (hs.trans (by decide : (3 : ZMod 139) = 124 + 18))⟩
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj with rfl | rfl <;>
    revert x <;> decide +kernel

-- Neither nontrivial power of the quotient of the two roots of x² - 3x + 8
-- can represent the class of the cyclotomic ratio modulo cubes.
public lemma local_23 {L : Type*} [Field L] [NumberField L]
    [IsCyclotomicExtension {23} ℚ L] {X c W : ℕ} (hx : 2 ≤ X) (hc : c = 1 ∨ c = 23)
    (he : (X ^ 23 - 1) / (X - 1) = c * W ^ 3) {ζ : L} (hz : IsPrimitiveRoot ζ 23)
    {a b : 𝓞 L} (hs : a + b = 3) (hp : a * b = 8) {j : ℕ} (hj : j < 3)
    {u : L} (h : u ^ 3 = frac X ζ / ((a : L) / (b : L)) ^ j) : j = 0 := by
  by_contra hj0
  obtain ⟨f, hf, hi⟩ := SmallSieve.specialize hz root64
  have hs' : f a + f b = 3 := by rw [← map_add, hs, map_ofNat]
  have hp' : f a * f b = 8 := by rw [← map_mul, hp, map_ofNat]
  have hi' : f hz.inv.toInteger = 63 := hi.trans (eq_inv_of_mul_eq_one_right (by decide)).symm
  obtain ⟨k, hk⟩ := witness (x := (X : ZMod 139)) hs' hp' (by omega : j = 1 ∨ j = 2)
  let n := 2 ^ k.val
  let A := ((X : 𝓞 L) - hz.toInteger ^ n) * b ^ j
  let B := ((X : 𝓞 L) - hz.inv.toInteger ^ n) * a ^ j
  have hfail : f A ≠ 0 ∧ f B ≠ 0 ∧ f A ^ 46 ≠ f B ^ 46 := by
    simp only [A, B, map_mul, map_sub, map_natCast, map_pow, hf, hi', n]
    exact of_decide_eq_true hk
  obtain ⟨v, hv⟩ := pow_two_cube hx hc he hz k.val
  have heq : (u / v) ^ 3 = (A : L) / (B : L) := by
    rw [div_pow, h, hv, div_div_div_comm, div_self (frac_ne hx hz.pow_eq_one), one_div,
      inv_div, div_pow, div_eq_mul_inv, inv_div, frac, div_mul_div_comm]
    change _ = algebraMap (𝓞 L) L A / algebraMap (𝓞 L) L B
    have h1 : algebraMap (𝓞 L) L hz.toInteger = ζ := rfl
    have h2 : algebraMap (𝓞 L) L hz.inv.toInteger = ζ⁻¹ := rfl
    simp only [A, B, map_mul, map_sub, map_natCast, map_pow, n, h1, h2, inv_pow]
  exact hfail.2.2 (SmallSieve.reduce_ratio (by decide : 0 < 3) (by decide) f heq
    hfail.1 hfail.2.1)

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSplit
