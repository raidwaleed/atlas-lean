/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RungeProduct
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Polynomial

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- The shift p in the second factor need not equal the first length s.
public theorem shifted_product_tail {p s r : ℕ} (hp : 2 ≤ p) (hs : 2 ≤ s) (hr : 1 ≤ r)
    (a b : ℕ) : ∃ P : Polynomial ℕ, P.eval 0 = a ∧ ∀ t : ℝ,
      (∑ i ∈ range s, t ^ i) ^ a * (∑ i ∈ range s, (t ^ p) ^ i) ^ b *
        (∑ i ∈ range r, (t ^ (p * s)) ^ i) = 1 + t * P.eval₂ (Nat.castRingHom ℝ) t := by
  obtain ⟨A, hA, hA'⟩ := product_tail hs (by decide : 1 ≤ 1) a
  obtain ⟨B, _, hB'⟩ := product_tail hs hr b
  -- Substitute T^p in the last two factors; the first factor controls the linear term.
  let C := B.comp (X ^ p)
  let P := A * (1 + X ^ p * C) + X ^ (p - 1) * C
  refine ⟨P, ?_, ?_⟩
  · simp [P, hA, show p ≠ 0 by omega, show p - 1 ≠ 0 by omega]
  intro t
  specialize hA' t
  specialize hB' (t ^ p)
  rw [geom_sum_one, mul_one] at hA'
  rw [← pow_mul t p s] at hB'
  rw [mul_assoc, hA', hB']
  simp only [P, C, eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, eval₂_comp]
  rw [show t ^ p = t * t ^ (p - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
  ring

private theorem three_factor_bound {p l a b : ℕ} (hp : 2 ≤ p) (ha : 0 < a)
    (hal : a < l) (hbl : b < l) {t : ℝ} (ht : t = (4 * (l : ℝ))⁻¹) :
    (∑ i ∈ range p, t ^ i) ^ a * (∑ i ∈ range p, (t ^ p) ^ i) ^ b *
      (∑ i ∈ range p, (t ^ (p ^ 2)) ^ i) ≤ 2 := by
  have hl : 0 < (l : ℝ) := by exact_mod_cast ha.trans hal
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by
    rw [ht]
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < 4 * l by omega))).le
  have hp' : t ^ p ≤ t := pow_le_of_le_one ht0.le ht1 (by omega)
  have hp2 : t ^ (p ^ 2) ≤ t ^ p :=
    pow_le_pow_of_le_one ht0.le ht1 (Nat.le_self_pow (by decide) _)
  have hprod := product_bound (r := p) hp (show 0 < a + b by omega)
    (show a + b < 2 * l by omega) (show t = (2 * ((2 * l : ℕ) : ℝ))⁻¹ by
      rw [ht, Nat.cast_mul, Nat.cast_ofNat]; ring)
  rw [pow_add] at hprod
  refine le_trans ?_ hprod
  gcongr

-- The three consecutive factors have a reciprocal product with linear coefficient a.
public theorem ramified_product {X p l a b : ℕ} (hx : 2 ≤ X) (hp : 2 ≤ p)
    (ha : 0 < a) (hal : a < l) (hbl : b < l) :
    ∃ P : Polynomial ℕ, P.eval 0 = a ∧ P.eval₂ (Nat.castRingHom ℝ) ((4 * (l : ℝ))⁻¹) ≤ 4 * l ∧
      (((X ^ p - 1) / (X - 1) : ℕ) : ℝ) ^ a *
        ((((X ^ p) ^ p - 1) / (X ^ p - 1) : ℕ) : ℝ) ^ b *
        ((((X ^ (p ^ 2)) ^ p - 1) / (X ^ (p ^ 2) - 1) : ℕ) : ℝ) =
      (X : ℝ) ^ ((p - 1) * (a + p * b + p ^ 2)) *
        (1 + (X : ℝ)⁻¹ * P.eval₂ (Nat.castRingHom ℝ) ((X : ℝ)⁻¹)) := by
  obtain ⟨P, h0, hP⟩ := shifted_product_tail hp hp (by omega : 1 ≤ p) a b
  simp only [← sq p] at hP
  refine ⟨P, h0, ?_, ?_⟩
  · have hl : 0 < (l : ℝ) := by exact_mod_cast ha.trans hal
    have hpos : 0 < 4 * (l : ℝ) := by positivity
    have hb := three_factor_bound hp ha hal hbl rfl
    rw [hP] at hb
    rw [← mul_le_mul_iff_of_pos_left (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    linarith only [hb]
  · have hp0 : p ≠ 0 := by omega
    have hxp := hx.trans (Nat.le_self_pow hp0 X)
    have hxp2 := hx.trans (Nat.le_self_pow (pow_ne_zero 2 hp0) X)
    have hd : (p - 1) * (a + p * b + p ^ 2) =
        (p - 1) * a + p * (p - 1) * b + p ^ 2 * (p - 1) := by ring
    rw [reciprocal_sum hx, reciprocal_sum hxp, reciprocal_sum hxp2, Nat.cast_pow X p,
      Nat.cast_pow X (p ^ 2), ← inv_pow, ← inv_pow, ← hP, hd]
    simp only [pow_add, pow_mul, mul_pow]
    ring

end MetaMathlibExt.NagellLjunggrenStructure.Internal
