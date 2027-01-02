/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenConsecutive
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenTaylorGap
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private theorem lift_one {b a l : ℕ} (hl : l.Prime) (ho : Odd l) (ha : 1 < a)
    (he : b + 1 = a ^ l) (hd : l ∣ b) :
    ¬l ∣ a ∧ l ∣ a - 1 ∧ multiplicity l b = multiplicity l (a - 1) + 1 := by
  have : Fact l.Prime := ⟨hl⟩
  have ha' : (a : ZMod l) = 1 := by
    rw [← ZMod.pow_card (a : ZMod l), ← Nat.cast_pow, ← he, Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_add, Nat.cast_one]
  have hna : ¬l ∣ a := by
    rw [← ZMod.natCast_eq_zero_iff, ha']
    exact one_ne_zero
  have hda : l ∣ a - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha.le, ha', Nat.cast_one, sub_self]
  have h := Nat.multiplicity_pow_sub_pow ho ha hda hna hl.ne_zero
  rw [one_pow, ← he, Nat.add_sub_cancel, Nat.multiplicity_self hl.one_lt] at h
  exact ⟨hna, hda, h⟩

-- A center which is an l-th power gives a second factor of l.
public theorem center_dvd {X l A : ℕ} (hx : 2 ≤ X) (hl : l.Prime)
    (ho : Odd l) (hd : l ∣ X) (ha : X + 1 = A ^ l) : ¬l ∣ A ∧ l ^ 2 ∣ X := by
  have ha1 : 1 < A := by
    by_contra! h
    have := pow_le_one₀ (Nat.zero_le A) h (n := l)
    omega
  obtain ⟨hna, hda, hma⟩ := lift_one hl ho ha1 ha hd
  have hx2 : 2 ≤ multiplicity l X := by
    have hle := (Nat.pow_dvd_iff_le_multiplicity hl.ne_one (by omega : A - 1 ≠ 0) (k := 1)).mp
      (by simpa using hda)
    omega
  exact ⟨hna, (Nat.pow_dvd_iff_le_multiplicity hl.ne_one (by omega : X ≠ 0)).mpr hx2⟩

-- Since l divides v - 1, the gcd of the two factors is l. Removing one
-- factor of l from the geometric sum yields a p-th power congruent to one.
private theorem quotient_power {X v p l d : ℕ} (hv : 2 ≤ v) (hl : l.Prime) (hd : 0 < d)
    (he : X ^ p + 1 = v ^ l) (hm : l * l ^ d ∣ v - 1) :
    ∃ C : ℕ, 1 < C ∧ C ^ p ≡ 1 [MOD l ^ d] ∧ C ^ p ≤ v ^ (l - 1) := by
  obtain ⟨heq, hmod⟩ := consecutive_quotient hv he
  have hlv : l ∣ v - 1 := (dvd_mul_right _ _).trans hm
  obtain ⟨D, hD⟩ := (hmod.dvd_iff hlv).mpr dvd_rfl
  have hDmod : D ≡ 1 [MOD l ^ d] := by
    apply Nat.ModEq.mul_left_cancel' hl.ne_zero
    rw [mul_one, ← hD]
    exact hmod.of_dvd hm
  have hDl : Nat.Coprime D l := ((hDmod.of_dvd (dvd_pow_self _ hd.ne')).gcd_eq).trans
    (Nat.gcd_one_left _)
  have hDv : Nat.Coprime D (v - 1) := by
    refine Nat.coprime_of_dvd fun q hq hqD hqv => ?_
    have hql := (hmod.dvd_iff hqv).mp (hD.symm ▸ dvd_mul_of_dvd_right hqD l)
    exact hq.not_dvd_one (hDl.gcd_eq_one ▸ Nat.dvd_gcd hqD hql)
  have hprod : D * ((v - 1) * l) = X ^ p := by rw [← heq, hD]; ring
  obtain ⟨C, hC⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr (hDv.mul_right hDl)) hprod
  refine ⟨C, ?_, hC ▸ hDmod, ?_⟩
  · have hlt : l < ∑ i ∈ range l, v ^ i := by
      have := hl.two_le
      calc
        _ = ∑ _i ∈ range l, (1 : ℕ) := by simp
        _ < _ := sum_lt_sum (fun i _ => Nat.one_le_pow i v (by omega))
          ⟨1, mem_range.mpr (by omega), by rw [pow_one]; omega⟩
    rw [hD, hC] at hlt
    by_contra! h
    have hle := Nat.mul_le_mul_left l (pow_le_one₀ (Nat.zero_le _) h (n := p))
    omega
  · apply Nat.le_of_mul_le_mul_left _ hl.pos
    rw [← hC, ← hD]
    calc
      _ ≤ ∑ _i ∈ range l, v ^ (l - 1) := by
        apply sum_le_sum
        intro i hi
        exact Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hi; omega)
      _ = _ := by simp

private theorem root_modulus {p l d C : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hlt : l < p) (hd : 0 < d) (hc : C ^ p ≡ 1 [MOD l ^ d]) : C ≡ 1 [MOD l ^ d] := by
  have hcop : Nat.Coprime (C ^ p) (l ^ d) := hc.gcd_eq.trans (Nat.gcd_one_left _)
  have hc' := Nat.ModEq.pow_totient (hcop.of_dvd_left (dvd_pow_self _ hp.ne_zero))
  have ht : Nat.Coprime p (l ^ d).totient := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Nat.totient_prime_pow_succ hl]
    refine Nat.Coprime.mul_right (((Nat.coprime_primes hp hl).mpr hlt.ne').pow_right _) ?_
    have := hl.two_le
    exact hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at hc hc'
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, ← orderOf_eq_one_iff, ← Nat.dvd_one]
  exact ht.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hc) (orderOf_dvd_of_pow_eq_one hc')

-- Two factors of l in X give at least 2p - 1 in v - 1. This makes the
-- p-th root of the reduced geometric sum large, and it is at most X.
public theorem consecutive_growth {X v p l : ℕ} (hx : 2 ≤ X) (hv : 2 ≤ v) (hp : p.Prime)
    (hl : l.Prime) (ho : Odd l) (hlt : l < p) (he : X ^ p + 1 = v ^ l) (hdx : l ^ 2 ∣ X) :
    l ^ (2 * p - 2) < X := by
  have : Fact l.Prime := ⟨hl⟩
  have hd : 0 < 2 * p - 2 := by have := hp.two_le; omega
  have hm : l * l ^ (2 * p - 2) ∣ v - 1 := by
    have hdiv : l ∣ X := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hdx
    have hx2 := (Nat.pow_dvd_iff_le_multiplicity hl.ne_one (by omega : X ≠ 0)).mp hdx
    obtain ⟨-, -, hmv⟩ := lift_one hl ho (show 1 < v by omega) he (dvd_pow hdiv hp.ne_zero)
    rw [Nat.multiplicity_pow] at hmv
    rw [← pow_succ', Nat.pow_dvd_iff_le_multiplicity hl.ne_one (by omega : v - 1 ≠ 0)]
    have := Nat.mul_le_mul_left p hx2
    omega
  obtain ⟨C, hc, hcmod, hcv⟩ := quotient_power hv hl hd he hm
  have hc1 := root_modulus hp hl hlt hd hcmod
  have hlow : l ^ (2 * p - 2) < C := by
    have hdvd := (Nat.modEq_iff_dvd' hc.le).mp hc1.symm
    have := Nat.le_of_dvd (by omega : 0 < C - 1) hdvd
    omega
  refine hlow.trans_le ((pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hp.ne_zero).mp ?_)
  have := Nat.pow_lt_pow_right (show 1 < v by omega) (Nat.sub_lt hl.pos (by decide : 0 < 1))
  omega

-- Cassels' divisibility for the base of the larger of the two consecutive powers.
public theorem consecutive_prime_dvd {X v p l : ℕ} (hx : 2 ≤ X) (hv : 2 ≤ v)
    (hp : p.Prime) (ho : Odd p) (hl : l.Prime) (hl' : Odd l) (he : X ^ p + 1 = v ^ l) : p ∣ v := by
  by_contra hn
  obtain ⟨hlt, hd, A, ha, had⟩ := consecutive_center hx hv hp ho hl he hn
  obtain ⟨hlA, hm⟩ := center_dvd hx hl hl' hd ha
  have hnp : ¬l ∣ p := hl.coprime_iff_not_dvd.mp ((Nat.coprime_primes hl hp).mpr hlt.ne)
  let s := p / l
  have hs : 0 < s := Nat.div_pos hlt.le hl.pos
  have hs₁ : l * s < p := (Nat.mul_div_le p l).lt_of_ne fun h => hnp ⟨s, h.symm⟩
  have hs₂ : p ≤ l * (s + 1) := by
    have h := Nat.mod_add_div p l
    have := Nat.mod_lt p hl.pos
    unfold s
    rw [Nat.mul_add, Nat.mul_one]
    omega
  apply even_taylor_gap hx hl hnp hlA hs hs₁ hs₂ _ ha had he
  apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hl.ne_zero).mp
  rw [← pow_mul, ← ha]
  refine lt_of_le_of_lt (Nat.pow_le_pow_right hl.pos ?_)
    ((consecutive_growth hx hv hp hl hl' hlt he hm).trans (Nat.lt_succ_self X))
  rw [mul_assoc, mul_comm s l]
  omega

-- For the least prime factor of m, raising to m is injective modulo this prime.
public theorem even_minFac_dvd {x v m l : ℕ} (hx : 2 ≤ x) (hv : 2 ≤ v) (hm : 2 ≤ m)
    (ho : Odd m) (hl : l.Prime) (hl' : Odd l) (he : x ^ m + 1 = v ^ l) : m.minFac ∣ x + 1 := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, hmd⟩ : p ∣ m := Nat.minFac_dvd _
  have hdo : Odd (p * d) := hmd ▸ ho
  have hd : d ≠ 0 := by rintro rfl; simp at hdo
  have hxd : 2 ≤ x ^ d := by
    exact hx.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < x) (show 1 ≤ d by omega))
  have hdiv : p ∣ v := consecutive_prime_dvd hxd hv hp (Nat.odd_mul.mp hdo).1 hl hl'
    (by rw [← pow_mul, mul_comm d p, ← hmd, he])
  have hz : (-(x : ZMod p)) ^ m = 1 := by
    have hcast : (x : ZMod p) ^ m + 1 = 0 := by
      rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add, he, Nat.cast_pow,
        (ZMod.natCast_eq_zero_iff _ _).mpr hdiv, zero_pow hl.ne_zero]
    rw [ho.neg_pow, neg_eq_iff_add_eq_zero]
    simpa [add_comm] using hcast
  have hx0 : -(x : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : m ≠ 0)] at hz
    exact zero_ne_one hz
  have hp2 := hp.two_le
  have hg : Nat.Coprime m (p - 1) := Nat.coprime_of_lt_minFac (by omega) (by change _ < p; omega)
  have hone : -(x : ZMod p) = 1 := by
    rw [← orderOf_eq_one_iff, ← Nat.dvd_one]
    exact hg.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0))
  change p ∣ x + 1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
  simpa [add_comm] using neg_eq_iff_add_eq_zero.mp hone

end MetaMathlibExt.NagellLjunggrenStructure.Internal
