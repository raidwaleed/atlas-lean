/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField
open NumberField Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSplit

-- At a reduction where z^i = X, the exponents of the two power characters are
-- obtained by dividing a and b by i modulo r, not multiplying by i.
@[expose] public def CarryFree (r a b i : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u + v < r ∧ i * u ≡ a [MOD r] ∧ i * v ≡ b [MOD r]

variable {r a b d X i t : ℕ} {R : Type*} [CommRing R]

private lemma sum_zero [Fact t.Prime] (m n : ℕ) (h : m + n < t - 1) :
    ∑ x : ZMod t, x ^ m * (1 - x) ^ n = 0 := by
  induction n generalizing m with
  | zero =>
    simpa using FiniteField.sum_pow_lt_card_sub_one (ZMod t) m (by rw [ZMod.card]; omega)
  | succ n ih =>
    have he (x : ZMod t) : x ^ m * (1 - x) ^ (n + 1) =
        x ^ m * (1 - x) ^ n - x ^ (m + 1) * (1 - x) ^ n := by ring
    simp only [he, sum_sub_distrib, ih m (by omega), ih (m + 1) (by omega), sub_zero]

private lemma character [Fact t.Prime] (hr : r.Prime) (hd : t - 1 = d * r)
    (hx : IsPrimitiveRoot (X : ZMod t) r) {z : R} (hz : IsPrimitiveRoot z r) :
    ∃ χ : MulChar (ZMod t) R, (∀ n : ℕ, 0 < n → n < r → χ ^ n ≠ 1) ∧
      ∀ x : ZMod t, x ≠ 0 → ∃ k : ℕ, χ x = z ^ k ∧ x ^ d = (X : ZMod t) ^ k := by
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod t)ˣ)
  have hgen : IsPrimitiveRoot (g : ZMod t) (t - 1) := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg,
      Nat.card_eq_fintype_card, ZMod.card_units]
  have htp : 1 < t := (Fact.out : Nat.Prime t).one_lt
  have hgd : IsPrimitiveRoot ((g : ZMod t) ^ d) r := hgen.pow (by omega) hd
  obtain ⟨w, hw, hwg⟩ := hx.eq_pow_of_pow_eq_one hgd.pow_eq_one
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hgd.ne_one hr.one_lt (hwg.symm.trans (pow_zero _))
  have hwz := hz.pow_of_coprime w (Nat.coprime_of_lt_prime hw0 hw hr).symm
  let y := (hwz.isUnit hr.ne_zero).unit
  have hy : y ∈ rootsOfUnity (Fintype.card (ZMod t)ˣ) R := by
    rw [ZMod.card_units, hd, mem_rootsOfUnity]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact (hwz.pow_eq_one_iff_dvd _).mpr (dvd_mul_left _ _)
  let χ := MulChar.ofRootOfUnity hy hg
  have hgenχ : χ (g : ZMod t) = z ^ w := MulChar.ofRootOfUnity_spec hy hg
  refine ⟨χ, ?_, ?_⟩
  · intro n hn hnr he
    apply hwz.pow_ne_one_of_pos_of_lt hn.ne' hnr
    rw [← hgenχ, ← MulChar.pow_apply' χ hn.ne', he, MulChar.one_apply g.isUnit]
  · intro x hne
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp
      ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hne)))
    have hxm : (g : ZMod t) ^ m = x := by
      rw [← Units.val_pow_eq_pow_val, hm, Units.val_mk0]
    refine ⟨w * m, ?_, ?_⟩
    · rw [← hxm, map_pow, hgenχ, pow_mul]
    · rw [← hxm, pow_right_comm, ← hwg, pow_mul]

private lemma char_reduction [Fact t.Prime] {z : R} (hz : IsPrimitiveRoot z r)
    {χ : MulChar (ZMod t) R}
    (hχ : ∀ x : ZMod t, x ≠ 0 → ∃ k : ℕ, χ x = z ^ k ∧ x ^ d = (X : ZMod t) ^ k)
    {S : Type*} [CommRing S] (e : R →+* S) (f : ZMod t →+* S) (hi : e (z ^ i) = X)
    {u : ℕ} (hu : 0 < u) (ha : 0 < a) (hdu : 0 < d) (he : i * u ≡ a [MOD r]) (x : ZMod t) :
    e (χ x ^ a) = f (x ^ (d * u)) := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, zero_pow ha.ne', zero_pow (Nat.mul_pos hdu hu).ne', map_zero,
      map_zero]
  obtain ⟨k, hk, heq⟩ := hχ x hx
  calc
    _ = e ((z ^ (i * u)) ^ k) := by
      rw [hk, pow_right_comm, pow_eq_pow_of_modEq he hz.pow_eq_one]
    _ = _ := by
      rw [pow_mul z, map_pow, map_pow, hi, pow_mul x, heq, map_pow f, map_pow f, map_natCast,
        pow_right_comm]

private lemma local_dvd [Fact t.Prime] {z : R} (hz : IsPrimitiveRoot z r)
    (hd : t - 1 = d * r) {χ : MulChar (ZMod t) R}
    (hχ : ∀ x : ZMod t, x ≠ 0 → ∃ k : ℕ, χ x = z ^ k ∧ x ^ d = (X : ZMod t) ^ k)
    (ha : 0 < a) (hb : 0 < b) (hc : CarryFree r a b i) :
    ∃ q : R, (X : R) - z ^ i ∣ jacobiSum (χ ^ a) (χ ^ b) - t * q := by
  let I : Ideal R := Ideal.span {(X : R) - z ^ i} ⊔ Ideal.span {(t : R)}
  let e := Ideal.Quotient.mk I
  have ht : (t : R ⧸ I) = 0 := by
    rw [← map_natCast e]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (show (t : R) ∈ I from Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  let f : ZMod t →+* R ⧸ I := ZMod.castHom (ringChar.dvd ht) _
  have hi : e (z ^ i) = X := by
    rw [← map_natCast e, eq_comm]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  obtain ⟨u, v, hu, hv, huv, hua, hvb⟩ := hc
  have hdt : 0 < d := by
    have := (Fact.out : t.Prime).one_lt
    by_contra! hd0
    rw [show d = 0 by omega, zero_mul] at hd
    omega
  have hex : d * u + d * v < t - 1 := by
    rw [hd, ← mul_add]
    exact Nat.mul_lt_mul_of_pos_left huv hdt
  have hvan : jacobiSum (χ ^ a) (χ ^ b) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change e _ = 0
    rw [jacobiSum, map_sum]
    refine Eq.trans ?_ ((congrArg f (sum_zero _ _ hex)).trans (map_zero f))
    rw [map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, MulChar.pow_apply' χ ha.ne', MulChar.pow_apply' χ hb.ne',
      char_reduction hz hχ e f hi hu ha hdt hua, char_reduction hz hχ e f hi hv hb hdt hvb,
      map_mul]
  obtain ⟨y, hy, w, hw, heq⟩ := Submodule.mem_sup.mp hvan
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hw
  refine ⟨q, ?_⟩
  rw [← heq, add_sub_cancel_right]
  exact Ideal.mem_span_singleton.mp hy

variable {L : Type*} [Field L] [NumberField L]

private lemma jacobi_conj [Fact t.Prime] {z : 𝓞 L} (B : 𝓞 L ≃+* 𝓞 L) (hB : z * B z = 1)
    {χ : MulChar (ZMod t) (𝓞 L)} (hχ : ∀ n : ℕ, 0 < n → n < r → χ ^ n ≠ 1)
    (hv : ∀ x : ZMod t, x ≠ 0 → ∃ k : ℕ, χ x = z ^ k ∧ x ^ d = (X : ZMod t) ^ k)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < r) :
    let J := jacobiSum (χ ^ a) (χ ^ b)
    J * B J = t := by
  let e := algebraMap (𝓞 L) L
  have hinj : Function.Injective e := RingOfIntegers.coe_injective
  have hi : χ.ringHomComp B.toRingHom = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    refine MulChar.ext fun x => ?_
    obtain ⟨k, hk, _⟩ := hv x x.ne_zero
    rw [MulChar.mul_apply, MulChar.one_apply x.isUnit, MulChar.ringHomComp_apply, hk, map_pow]
    change z ^ k * B z ^ k = 1
    rw [← mul_pow, hB, one_pow]
  have hJ : B (jacobiSum (χ ^ a) (χ ^ b)) = jacobiSum (χ ^ a)⁻¹ (χ ^ b)⁻¹ := by
    change B.toRingHom (jacobiSum (χ ^ a) (χ ^ b)) = _
    rw [← jacobiSum_ringHomComp _ _ B.toRingHom, ← MulChar.ringHomComp_pow,
      ← MulChar.ringHomComp_pow, hi, inv_pow, inv_pow]
  have hne (n : ℕ) (hn : 0 < n) (hnr : n < r) : (χ ^ n).ringHomComp e ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff hinj).mpr (hχ n hn hnr)
  have hm : (χ ^ a).ringHomComp e * (χ ^ b).ringHomComp e ≠ 1 := by
    rw [← MulChar.ringHomComp_mul, ← pow_add]
    exact hne _ (by omega) hab
  have hchar : ringChar L ≠ ringChar (ZMod t) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out : t.Prime).ne_zero.symm
  dsimp only
  rw [hJ]
  apply hinj
  rw [map_mul, ← jacobiSum_ringHomComp, ← jacobiSum_ringHomComp, ← MulChar.ringHomComp_inv,
    ← MulChar.ringHomComp_inv, jacobiSum_mul_jacobiSum_inv hchar (hne _ ha (by omega))
      (hne _ hb (by omega)) hm, ZMod.card, map_natCast]

-- One Jacobi sum supplies divisibility at every carry-free index simultaneously.
public lemma jacobi_factor (hr : r.Prime) (ht : t.Prime) (hx : IsPrimitiveRoot (X : ZMod t) r)
    {z : 𝓞 L} (hz : IsPrimitiveRoot z r) (B : 𝓞 L ≃+* 𝓞 L) (hB : z * B z = 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < r) :
    ∃ J : 𝓞 L, J * B J = t ∧ ∀ i, CarryFree r a b i → ∃ q, (X : 𝓞 L) - z ^ i ∣ J - t * q := by
  have : Fact t.Prime := ⟨ht⟩
  have hne := (hx.isUnit hr.ne_zero).ne_zero
  have hdvd := hx.dvd_of_pow_eq_one (t - 1) (by
    simpa using FiniteField.pow_card_sub_one_eq_one (X : ZMod t) hne)
  obtain ⟨d, hd⟩ := hdvd
  rw [mul_comm] at hd
  obtain ⟨χ, hχ, hv⟩ := character hr hd hx hz
  exact ⟨_, jacobi_conj B hB hχ hv ha hb hab, fun _ hc => local_dvd hz hd hv ha hb hc⟩

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSplit
