/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Norm
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeCount
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeLocal
import Mathlib.Tactic.Ring

open NumberField IsCyclotomicExtension Finset
open scoped NumberField

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private theorem integral_factors {L : Type*} [Field L] {a b U : L}
    (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (hu : a * U ^ 3 = b) :
    IsIntegral ℤ (a * (1 - U) ^ 3) ∧ IsIntegral ℤ (a ^ 2 * (1 + U + U ^ 2) ^ 3) := by
  have h₁ : IsIntegral ℤ (a * U) := by
    apply IsIntegral.of_pow (by decide : 0 < 3)
    rw [mul_pow, pow_succ a 2, mul_assoc, hu]
    exact (ha.pow 2).mul hb
  have h₂ : IsIntegral ℤ (a * U ^ 2) := by
    apply IsIntegral.of_pow (by decide : 0 < 3)
    rw [mul_pow, pow_right_comm U, pow_succ' a 2, mul_assoc, ← mul_pow, hu]
    exact ha.mul (hb.pow 2)
  constructor
  · convert (((((ha.sub hb).add h₂).add h₂).add h₂).sub h₁).sub h₁ |>.sub h₁ using 1
    rw [← hu]
    ring
  · have hg := (ha.add h₁).add h₂
    have hh := (h₁.add h₂).add hb
    convert ((hg.pow 2).add (hg.mul hh)).add (hh.pow 2) using 1
    rw [← hu]
    ring

private theorem product_lower {L : Type*} [Field L] [NumberField L] [IsTotallyComplex L]
    {t : L} (ht : IsIntegral ℤ t) (hn : t ≠ 0) : 1 ≤ ∏ w : InfinitePlace L, w t := by
  let a : 𝓞 L := ⟨t, ht⟩
  have ha : a ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mp hn
  have hnorm : (1 : ℝ) ≤ |Algebra.norm ℚ (a : L)| := by
    rw [← Algebra.coe_norm_int, ← Int.cast_abs, Rat.cast_intCast]
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)
  rw [← InfinitePlace.prod_eq_abs_norm] at hnorm
  simp only [IsTotallyComplex.mult_eq, prod_pow] at hnorm
  by_contra! hlt
  have hpos : 0 ≤ ∏ w : InfinitePlace L, w t := prod_nonneg fun w _ => apply_nonneg w _
  exact (pow_lt_one₀ hpos hlt (by decide : 2 ≠ 0)).not_ge hnorm

public theorem no_single_cube {r X : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) (h6 : r % 6 = 5)
    (hsize : 256 ≤ X ∧ 2 * 11 ^ (r / 6) ≤ X) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {r} ℚ L] {ζ U : L} (hz : IsPrimitiveRoot ζ r)
    (hu : U ^ 3 = ((X : L) - ζ) / ((X : L) - ζ⁻¹)) : False := by
  have : Fact r.Prime := ⟨hr⟩
  have : IsCMField L := IsCyclotomicExtension.Rat.isCMField L (S := {r}) ⟨r, rfl, by omega⟩
  have hcard : Fintype.card (InfinitePlace L) = 3 * (r / 6) + 2 := by
    have hc := InfinitePlace.sum_mult_eq (K := L)
    simp only [IsTotallyComplex.mult_eq, sum_const, card_univ, smul_eq_mul,
      IsCyclotomicExtension.Rat.finrank r L, Nat.totient_prime hr] at hc
    omega
  let a := (X : L) - ζ⁻¹
  let b := (X : L) - ζ
  have ha0 : a ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have hXr : X ^ r = 1 := by
      exact_mod_cast (show (X : L) ^ r = 1 by rw [he, inv_pow, hz.pow_eq_one, inv_one])
    have := Nat.le_self_pow hr.ne_zero X
    omega
  have hab : a ≠ b := by
    intro h
    have hi : ζ⁻¹ = ζ := sub_right_injective h
    have hd := hz.dvd_of_pow_eq_one 2 (by
      simpa only [sq, hi] using inv_mul_cancel₀ (hz.ne_zero hr.ne_zero))
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have he : a * U ^ 3 = b := by rw [hu]; exact mul_div_cancel₀ _ ha0
  have hne : (1 - U) * (1 + U + U ^ 2) ≠ 0 := by
    rw [show (1 - U) * (1 + U + U ^ 2) = 1 - U ^ 3 by ring]
    intro h
    exact hab (by rw [← sub_eq_zero.mp h, mul_one] at he; exact he)
  have hi := integral_factors ((isIntegral_natCast X).sub (hz.inv.isIntegral hr.pos))
    ((isIntegral_natCast X).sub (hz.isIntegral hr.pos)) he
  have hE := product_lower hi.1 (mul_ne_zero ha0 (pow_ne_zero _ (left_ne_zero_of_mul hne)))
  have hF := product_lower hi.2
    (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ (right_ne_zero_of_mul hne)))
  refine prime_cube_count (x := (X : ℝ)) (by exact_mod_cast hsize.1)
    (by exact_mod_cast hsize.2) hcard _ _ (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    hE hF ?_
  intro w
  let φ := w.embedding
  have hz' : ‖φ ζ‖ = 1 := (hz.map_of_injective φ.injective).norm'_eq_one hr.ne_zero
  have hu' := congrArg φ hu
  simp only [map_pow, map_div₀, map_sub, map_natCast, map_inv₀] at hu'
  have hloc := prime_cube_local (x := (X : ℝ)) (u := φ U) (by exact_mod_cast hsize.1) hz'
    (by simpa only [Complex.ofReal_natCast] using hu')
  simpa only [← InfinitePlace.norm_embedding_eq, a, map_pow, map_mul, map_sub, map_one,
    map_add, map_natCast, map_inv₀, Complex.ofReal_natCast, norm_mul, norm_pow] using hloc

end MetaMathlibExt.NagellLjunggrenStructure.Internal
