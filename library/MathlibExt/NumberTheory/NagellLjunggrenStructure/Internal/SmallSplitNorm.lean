/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.GeneralSplit
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField ComplexConjugate
open NumberField IsCyclotomicExtension IsCMField Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal
namespace SmallSplit

open GeneralSplit

variable {r X W c l : ℕ} {L : Type*} [Field L]

-- If V^l = B then V and VU are integral and (V - VU)^l = B(1 - U)^l.
public lemma integral_difference (φ : L →ₐ[ℤ] ℂ) (hl : 0 < l) {B C U : L}
    (hB : IsIntegral ℤ B) (hC : IsIntegral ℤ C) (hne : B - C ≠ 0) (he : B * U ^ l = C) :
    ∃ D : 𝓞 L, algebraMap (𝓞 L) L D = B * (1 - U) ^ l ∧
      ∃ E : 𝓞 L, algebraMap (𝓞 L) L (D * E) = (B - C) ^ l := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (φ B) hl
  have hvu : (v * φ U) ^ l = φ C := by rw [mul_pow, hv, ← map_pow, ← map_mul, he]
  let V : 𝓞 ℂ := ⟨v, IsIntegral.of_pow hl (hv.symm ▸ hB.map φ)⟩
  let T : 𝓞 ℂ := ⟨v * φ U, IsIntegral.of_pow hl (hvu.symm ▸ hC.map φ)⟩
  let e := algebraMap (𝓞 ℂ) ℂ
  have hV : e V = v := rfl
  have hT : e T = v * φ U := rfl
  let D := B * (1 - U) ^ l
  have hD : φ D = e ((V - T) ^ l) := by
    rw [map_pow, map_sub, hV, hT, ← mul_one_sub, mul_pow, hv]
    simp only [D, map_mul, map_pow, map_sub, map_one]
  have hi : IsIntegral ℤ D := by
    apply (isIntegral_algHom_iff φ φ.injective).mp
    rw [hD]
    exact ((V - T) ^ l).property
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow V T l) l
  have hh : φ ((B - C) ^ l) = φ D * e q := by
    rw [hD, ← map_mul, ← hq]
    simp only [map_pow, map_sub, hV, hT, hv, hvu]
  have hd0 : φ D ≠ 0 := left_ne_zero_of_mul
    (hh ▸ (map_ne_zero_iff φ φ.injective).mpr (pow_ne_zero l hne))
  let E := (B - C) ^ l / D
  have hj : IsIntegral ℤ E := by
    apply (isIntegral_algHom_iff φ φ.injective).mp
    unfold E
    rw [map_div₀, hh, mul_div_cancel_left₀ _ hd0]
    exact q.property
  refine ⟨⟨D, hi⟩, rfl, ⟨E, hj⟩, ?_⟩
  change D * ((B - C) ^ l / D) = _
  exact mul_div_cancel₀ _ ((map_ne_zero_iff φ φ.injective).mp hd0)

private lemma rational_bound (hr : r.Prime) (hc : c = 1 ∨ c = r) (hl : 0 < l)
    {q : ℚ} (hq : 0 ≤ q) {m : ℕ} (hm : r ∣ m) (hm' : m ∣ r ^ l)
    (he : q ^ l = ((c ^ (l - 1) * m : ℕ) : ℚ)) : q = r := by
  have hi : IsIntegral ℤ q := by
    apply IsIntegral.of_pow hl
    rw [he]
    exact isIntegral_natCast _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (n : ℚ) = q at hn
  have hnq : (n.natAbs : ℚ) = q := by
    rw [Nat.cast_natAbs, Int.cast_abs, hn, abs_of_nonneg hq]
  rw [← hnq] at he ⊢
  have he' : n.natAbs ^ l = c ^ (l - 1) * m := by exact_mod_cast he
  have hrn : r ∣ n.natAbs := hr.dvd_of_dvd_pow (he' ▸ dvd_mul_of_dvd_right hm (c ^ (l - 1)))
  have hdiv : n.natAbs ^ l ∣ r ^ (l - 1 + l) := by
    rw [he', pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (by rcases hc with rfl | rfl <;> simp) _) hm'
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hr).mp ((dvd_pow_self _ hl.ne').trans hdiv)
  rw [hk, ← pow_mul] at hdiv
  have hle := (Nat.pow_le_pow_iff_right hr.one_lt).mp
    (Nat.le_of_dvd (pow_pos hr.pos _) hdiv)
  have hk0 : k ≠ 0 := by
    intro heq
    rw [hk, heq, pow_zero] at hrn
    exact hr.not_dvd_one hrn
  have hk1 : k = 1 := by
    by_contra h
    have := Nat.mul_le_mul_right l (by omega : 2 ≤ k)
    omega
  rw [hk, hk1, pow_one]

variable [NumberField L] [IsCMField L]

-- The integral difference changes sign under conjugation for odd l.
public lemma anti_real (φ : L →+* ℂ) {B C U : L} (hB : B ≠ 0)
    (hcj : complexConj L B = C) (hcj' : complexConj L C = B)
    (hl : Odd l) (he : B * U ^ l = C) :
    complexConj L (B * (1 - U) ^ l) = -(B * (1 - U) ^ l) := by
  have hu : U * complexConj L U = 1 := by
    have hp : (U * complexConj L U) ^ l = 1 := by
      have hu' : C * complexConj L U ^ l = B := by
        simpa only [map_mul, map_pow, hcj, hcj'] using congrArg (complexConj L) he
      apply mul_left_cancel₀ hB
      rw [mul_pow, ← mul_assoc, he, hu', mul_one]
    have hp' := congrArg φ hp
    rw [map_pow, map_mul, complexEmbedding_complexConj, Complex.mul_conj', map_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one] at hp'
    have hl0 : l ≠ 0 := by obtain ⟨k, hk⟩ := hl; omega
    have hnorm : ‖φ U‖ ^ 2 = 1 := (pow_left_inj₀ (sq_nonneg _) zero_le_one hl0).mp
      ((Complex.ofReal_injective hp').trans (one_pow _).symm)
    apply φ.injective
    rw [map_mul, complexEmbedding_complexConj, Complex.mul_conj', ← Complex.ofReal_pow,
      hnorm, Complex.ofReal_one, map_one]
  rw [map_mul, map_pow, map_sub, map_one, hcj, ← he, mul_assoc, ← mul_pow, mul_sub, mul_one,
    hu, ← neg_sub, hl.neg_pow, mul_neg]

variable [Fact r.Prime] [IsCyclotomicExtension {r} ℚ L] {ζ : L}

-- An anti-real integer vanishes modulo the prime over r.
public lemma anti_norm (hr5 : 5 ≤ r) (hz : IsPrimitiveRoot ζ r)
    (hζ : hz.toInteger * bar L hz.toInteger = 1) {D : 𝓞 L} (hD : bar L D = -D) :
    r ∣ (Algebra.norm ℤ D).natAbs := by
  let f := Ideal.Quotient.mk (Ideal.span {hz.toInteger - 1})
  have he : f hz.toInteger = f 1 := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
  have hf : f.toIntAlgHom = (f.comp (bar L).toRingHom).toIntAlgHom := by
    apply hz.integralPowerBasis.algHom_ext
    rw [hz.integralPowerBasis_gen, RingHom.toIntAlgHom_apply, RingHom.toIntAlgHom_apply,
      RingHom.comp_apply]
    have h := congrArg f hζ
    rw [map_mul, he, map_one, one_mul] at h
    exact he.trans ((map_one f).trans h.symm)
  have heD : f D = f (bar L D) := DFunLike.congr_fun hf D
  rw [hD] at heD
  have hd : hz.toInteger - 1 ∣ 2 * D := by
    rw [two_mul, ← sub_neg_eq_add]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heD)
  have hn := Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ) hd)
  rw [hz.norm_toInteger_sub_one_of_prime_ne_two' (by omega), Int.natAbs_natCast,
    map_mul, Int.natAbs_mul] at hn
  have hr : r.Prime := Fact.out
  refine (hr.dvd_mul.mp hn).resolve_left ?_
  have ht : Algebra.norm ℤ (2 : 𝓞 L) = 2 ^ Module.finrank ℤ (𝓞 L) := by
    simpa using (Algebra.norm_natCast (S := 𝓞 L) ℤ 2)
  rw [ht, Int.natAbs_pow]
  intro h
  have h2 : r ∣ 2 := hr.dvd_of_dvd_pow h
  have := Nat.le_of_dvd (by decide : 0 < 2) h2
  omega

private lemma diff_norm (hr5 : 5 ≤ r) (hz : IsPrimitiveRoot ζ r)
    (hζ : hz.toInteger * bar L hz.toInteger = 1) :
    (Algebra.norm ℤ (hz.toInteger - bar L hz.toInteger)).natAbs = r := by
  classical
  have hr : r.Prime := Fact.out
  have h := hz.toInteger_isPrimitiveRoot
  have hne : hz.toInteger ≠ bar L hz.toInteger := by
    intro he
    apply h.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega)
    simpa only [pow_two, ← he] using hζ
  have hpair := h.nthRootsFinset_pairwise_associated_sub_one_sub_of_prime hr
    ((Polynomial.mem_nthRootsFinset hr.pos _).mpr h.pow_eq_one)
    ((Polynomial.mem_nthRootsFinset hr.pos _).mpr (h.map_of_injective (bar L).injective).pow_eq_one)
    hne
  have hn := Int.associated_iff_natAbs.mp (hpair.map (Algebra.norm ℤ))
  rw [hz.norm_toInteger_sub_one_of_prime_ne_two' (by omega), Int.natAbs_natCast] at hn
  exact hn.symm

private lemma norm_of_ratio (hr5 : 5 ≤ r) (hc : c = 1 ∨ c = r) (hl : Odd l)
    (hz : IsPrimitiveRoot ζ r) (φ : L →+* ℂ) {B C : 𝓞 L} {U : L}
    (hn : Algebra.norm ℤ B = (c : ℤ) * W ^ l)
    (hd : (Algebra.norm ℤ (B - C)).natAbs = r)
    (hB : (B : L) ≠ 0) (hcj : bar L B = C) (hcj' : bar L C = B)
    (he : (B : L) * U ^ l = (C : L)) :
    (c : ℚ) * W * |Algebra.norm ℚ (1 - U)| = r := by
  have hl0 : 0 < l := by obtain ⟨k, hk⟩ := hl; omega
  have hne : (B : L) - (C : L) ≠ 0 := by
    intro h
    have hbc := RingOfIntegers.ext (sub_eq_zero.mp h)
    rw [hbc, sub_self, Algebra.norm_zero, Int.natAbs_zero] at hd
    omega
  obtain ⟨D, hD, E, hE⟩ := integral_difference (B := (B : L)) (C := (C : L))
    φ.toIntAlgHom hl0 B.property C.property hne he
  have hcD : bar L D = -D := by
    apply RingOfIntegers.coe_injective
    change complexConj L (algebraMap (𝓞 L) L D) = _
    rw [map_neg, hD]
    exact anti_real φ hB (congrArg (algebraMap (𝓞 L) L) hcj)
      (congrArg (algebraMap (𝓞 L) L) hcj') hl he
  have hdiv : D ∣ (B - C) ^ l := by
    refine ⟨E, RingOfIntegers.coe_injective ?_⟩
    rw [hE, map_pow, map_sub]
  have hnorm := Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ) hdiv)
  rw [map_pow, Int.natAbs_pow, hd] at hnorm
  refine rational_bound Fact.out hc hl0 (by positivity)
    (anti_norm hr5 hz (root_bar φ hz.toInteger_isPrimitiveRoot (by omega)) hcD) hnorm ?_
  have hnB : Algebra.norm ℚ (B : L) = (c : ℚ) * (W : ℚ) ^ l := by
    rw [← Algebra.coe_norm_int, hn]
    push_cast
    rfl
  have hnD : ((Algebra.norm ℤ D).natAbs : ℚ) =
      (c : ℚ) * W ^ l * |Algebra.norm ℚ (1 - U)| ^ l := by
    rw [Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int]
    change |Algebra.norm ℚ (algebraMap (𝓞 L) L D)| = _
    rw [hD, map_mul, hnB, map_pow, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
  rw [Nat.cast_mul, hnD, Nat.cast_pow, mul_pow, mul_pow,
    show (c : ℚ) ^ l = (c : ℚ) ^ (l - 1) * c from
      (congrArg ((c : ℚ) ^ ·) (Nat.sub_add_cancel hl0)).symm.trans (pow_succ _ _)]
  ring

end SmallSplit

open GeneralSplit SmallSplit

-- The norm only requires odd l, not the exclusion of the diagonal in the extraction.
public theorem split_norm_identity {r X W c l : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hx : 2 ≤ X) (hc : c = 1 ∨ c = r) (hl : l.Prime) (hl3 : 3 ≤ l)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {r} ℚ L] {ζ : L} (hz : IsPrimitiveRoot ζ r) {U : L}
    (hU : U ^ l = ((X : L) - ζ) / ((X : L) - ζ⁻¹)) :
    (c : ℚ) * W * |Algebra.norm ℚ (1 - U)| = r := by
  have : Fact r.Prime := ⟨hr⟩
  have : IsCMField L := Rat.isCMField L (S := {r}) ⟨r, rfl, by omega⟩
  let φ := (IsAlgClosed.lift (R := ℚ) (S := L) (M := ℂ)).toRingHom
  let z := hz.toInteger
  let B : 𝓞 L := (X : 𝓞 L) - bar L z
  let C : 𝓞 L := (X : 𝓞 L) - z
  have hzbar : z * bar L z = 1 := root_bar φ hz.toInteger_isPrimitiveRoot hr.ne_zero
  have hbar : bar L (bar L z) = z := by
    have hb0 := (map_ne_zero_iff (bar L) (bar L).injective).mpr
      (hz.toInteger_isPrimitiveRoot.isUnit hr.ne_zero).ne_zero
    apply mul_left_cancel₀ hb0
    rw [← map_mul, hzbar, map_one, mul_comm, hzbar]
  have hcj : bar L B = C := by simp only [B, C, map_sub, map_natCast, hbar]
  have hcj' : bar L C = B := by simp only [B, C, map_sub, map_natCast]
  have hez : algebraMap (𝓞 L) L z = ζ := rfl
  have hez' : algebraMap (𝓞 L) L (bar L z) = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa only [map_mul, map_one, hez] using congrArg (algebraMap (𝓞 L) L) hzbar
  have hbe : (B : L) = (X : L) - ζ⁻¹ := by
    change algebraMap (𝓞 L) L ((X : 𝓞 L) - bar L z) = _
    rw [map_sub, map_natCast, hez']
  have hce : (C : L) = (X : L) - ζ := by
    change algebraMap (𝓞 L) L ((X : 𝓞 L) - z) = _
    rw [map_sub, map_natCast, hez]
  have hb : (B : L) ≠ 0 := by
    rw [hbe]
    intro h
    have hpow := (congrArg (· ^ r) (sub_eq_zero.mp h)).trans hz.inv.pow_eq_one
    exact (Nat.one_lt_pow hr.ne_zero hx).ne' (by exact_mod_cast hpow)
  refine norm_of_ratio hr5 hc (hl.odd_of_ne_two (by omega)) hz φ ?_ ?_ hb hcj hcj' ?_
  · have hn : Algebra.norm ℤ (bar L C) = Algebra.norm ℤ C :=
      Algebra.norm_eq_of_algEquiv (bar L).toIntAlgEquiv C
    rw [← hcj', hn]
    rw [← Nat.geomSum_eq hx] at he
    exact (norm_difference hz X).trans (by rw [he, Nat.cast_mul, Nat.cast_pow])
  · rw [show B - C = z - bar L z by unfold B C; ring]
    exact diff_norm hr5 hz hzbar
  · rw [← hbe, ← hce] at hU
    exact (mul_comm _ _).trans ((eq_div_iff hb).mp hU)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
