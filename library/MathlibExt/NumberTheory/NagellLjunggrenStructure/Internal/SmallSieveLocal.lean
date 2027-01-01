/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.FieldTheory.Finite.Basic

open scoped NumberField
open NumberField Polynomial

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSieve

variable {r l t : ℕ} [Fact t.Prime] {L : Type*} [Field L] [NumberField L]

public lemma specialize [NeZero r] [IsCyclotomicExtension {r} ℚ L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ r) {z : ZMod t} (hz : IsPrimitiveRoot z r) :
    ∃ f : 𝓞 L →+* ZMod t, f hζ.toInteger = z ∧ f hζ.inv.toInteger = z⁻¹ := by
  have hmin : minpoly ℤ hζ.integralPowerBasis.gen = cyclotomic r ℤ := by
    rw [hζ.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe]
    exact (cyclotomic_eq_minpoly hζ (NeZero.pos r)).symm
  have hroot : aeval z (minpoly ℤ hζ.integralPowerBasis.gen) = 0 := by
    rw [hmin, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hz.isRoot_cyclotomic (NeZero.pos r)
  let f := (hζ.integralPowerBasis.lift z hroot).toRingHom
  have hf : f hζ.toInteger = z := by
    rw [← hζ.integralPowerBasis_gen]
    exact hζ.integralPowerBasis.lift_gen z hroot
  refine ⟨f, hf, eq_inv_of_mul_eq_one_left ?_⟩
  have hi : hζ.inv.toInteger * hζ.toInteger = 1 :=
    RingOfIntegers.ext (inv_mul_cancel₀ (hζ.ne_zero (NeZero.ne r)))
  rw [← hf, ← map_mul, hi, map_one]

-- Clearing the denominator before specializing avoids any assumption
-- on how the numerator and denominator of U reduce separately.
omit [NumberField L] in
public lemma reduce_ratio (hl : 0 < l) (hd : l ∣ t - 1) (f : 𝓞 L →+* ZMod t)
    {A B : 𝓞 L} {U : L} (hU : U ^ l = (A : L) / (B : L))
    (hA : f A ≠ 0) (hB : f B ≠ 0) : f A ^ ((t - 1) / l) = f B ^ ((t - 1) / l) := by
  have hb : (B : L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr fun h =>
    hB (by rw [h, map_zero])
  have he : (U * (B : L)) ^ l = (A : L) * (B : L) ^ (l - 1) := by
    rw [mul_pow, hU, show (B : L) ^ l = B * (B : L) ^ (l - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hl], ← mul_assoc, div_mul_cancel₀ _ hb]
  have hi : IsIntegral ℤ (U * (B : L)) := by
    apply IsIntegral.of_pow hl
    rw [he]
    exact (RingOfIntegers.isIntegral_coe A).mul ((RingOfIntegers.isIntegral_coe B).pow _)
  let C : 𝓞 L := ⟨_, hi⟩
  have hc : C ^ l = A * B ^ (l - 1) := RingOfIntegers.ext he
  have hr : (f C / f B) ^ l = f A / f B := by
    rw [div_pow, ← map_pow, hc, map_mul, map_pow,
      show f B ^ l = f B ^ (l - 1) * f B by rw [← pow_succ, Nat.sub_add_cancel hl]]
    field_simp
  have hnz : f C / f B ≠ 0 := fun h0 => div_ne_zero hA hB
    (by rw [← hr, h0, zero_pow hl.ne'])
  rw [← div_eq_one_iff_eq (pow_ne_zero _ hB), ← div_pow, ← hr, ← pow_mul,
    Nat.mul_div_cancel' hd, ZMod.pow_card_sub_one_eq_one hnz]

public theorem local_twist [IsCyclotomicExtension {r} ℚ L] {X m : ℕ} {ζ U : L}
    (hr : 0 < r) (hl : 0 < l) (hd : l ∣ t - 1) (hζ : IsPrimitiveRoot ζ r)
    (hU : U ^ l = ζ ^ m * (((X : L) - ζ) / ((X : L) - ζ⁻¹)))
    {z : ZMod t} (hz : IsPrimitiveRoot z r) (hx : (X : ZMod t) ≠ z) (hy : (X : ZMod t) ≠ z⁻¹) :
    (z ^ m * ((X : ZMod t) - z)) ^ ((t - 1) / l) = ((X : ZMod t) - z⁻¹) ^ ((t - 1) / l) := by
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨f, hf, hi⟩ := specialize hζ hz
  let A : 𝓞 L := hζ.toInteger ^ m * (X - hζ.toInteger)
  let B : 𝓞 L := X - hζ.inv.toInteger
  have ha : f A = z ^ m * ((X : ZMod t) - z) := by
    simp only [A, map_mul, map_pow, map_sub, map_natCast, hf]
  have hb : f B = (X : ZMod t) - z⁻¹ := by simp only [B, map_sub, map_natCast, hi]
  rw [← ha, ← hb]
  refine reduce_ratio hl hd f (U := U) ?_ ?_ ?_
  · change U ^ l = algebraMap (𝓞 L) L A / algebraMap (𝓞 L) L B
    simp only [A, B, map_mul, map_pow, map_sub, map_natCast, mul_div_assoc]
    exact hU
  · rw [ha]
    exact mul_ne_zero (pow_ne_zero _ (hz.ne_zero hr.ne')) (sub_ne_zero.mpr hx)
  · rw [hb]
    exact sub_ne_zero.mpr hy

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSieve
