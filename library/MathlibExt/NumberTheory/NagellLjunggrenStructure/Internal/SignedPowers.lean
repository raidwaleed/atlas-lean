/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Norm.Basic

noncomputable section

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SignedPowers

variable {S : Type*} [CommRing S]

@[expose] public def mass (x : S) : ℕ := (Algebra.norm ℤ x).natAbs

public lemma mass_powers (x y : S) (m n : ℕ) :
    mass (x ^ m * y ^ n) = mass x ^ m * mass y ^ n := by
  simp only [mass, map_mul, map_pow, Int.natAbs_mul, Int.natAbs_pow]

public lemma not_unit {x : S} (h : 1 < mass x) : ¬ IsUnit x := by
  intro hu
  exact h.ne' (Int.isUnit_iff_natAbs_eq.mp (hu.map (Algebra.norm ℤ)))

-- A negative exponent interchanges the numerator and denominator.
@[expose] public def pick {α : Type*} (a : ℤ) (x y : α) : α := if 0 ≤ a then x else y

public lemma pick_clear {T : Type*} [Field T] (f : S →+* T) (hf : Function.Injective f)
    {x y : S} (hx : x ≠ 0) (hy : y ≠ 0) (a : ℤ) :
    (f x / f y) ^ a * f (pick a y x) ^ a.natAbs = f (pick a x y) ^ a.natAbs := by
  cases a with
  | ofNat n =>
    simp only [pick, Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_true, Int.natAbs_natCast,
      zpow_natCast, div_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero n ((map_ne_zero_iff f hf).mpr hy))
  | negSucc n =>
    simp only [pick, not_le.mpr (Int.negSucc_lt_zero n), ite_false, Int.natAbs_negSucc,
      zpow_negSucc, div_pow, inv_div]
    exact div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero_iff f hf).mpr hx))

public lemma denom_mass {x y r s : S} {W : ℕ} (hx : mass x = W) (hy : mass y = W)
    (hr : mass r = W) (hs : mass s = W) (a b : ℤ) :
    mass (pick a y x ^ a.natAbs * pick b s r ^ b.natAbs) = W ^ (a.natAbs + b.natAbs) := by
  rw [mass_powers, pow_add]
  simp only [pick, apply_ite mass, hx, hy, hr, hs, ite_self]

public lemma mono_coprime {x y r s : S} (hxy : IsCoprime x y) (hrs : IsCoprime r s)
    (h : IsCoprime (x * y) (r * s)) (a b : ℤ) :
    IsCoprime (pick a x y ^ a.natAbs * pick b r s ^ b.natAbs)
      (pick a y x ^ a.natAbs * pick b s r ^ b.natAbs) := by
  have pair {p q : S} (hpq : IsCoprime p q) (m : ℤ) :
      IsCoprime (pick m p q) (pick m q p) := by
    unfold pick
    split
    · exact hpq
    · exact hpq.symm
  have cross {p q t u : S} (hpq : IsCoprime (p * q) (t * u)) (m n : ℤ) :
      IsCoprime (pick m p q) (pick n u t) := by
    unfold pick
    split_ifs
    · exact hpq.of_mul_left_left.of_mul_right_right
    · exact hpq.of_mul_left_left.of_mul_right_left
    · exact hpq.of_mul_left_right.of_mul_right_right
    · exact hpq.of_mul_left_right.of_mul_right_left
  exact ((pair hxy a).pow.mul_right (cross h a b).pow).mul_left
    ((cross h.symm b a).pow.mul_right (pair hrs b).pow)

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SignedPowers
