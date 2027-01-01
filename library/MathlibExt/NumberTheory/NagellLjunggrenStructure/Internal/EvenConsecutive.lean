/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private theorem succ_power_gap {x n : ℕ} (hx : 0 < x) (hn : 2 ≤ n) :
    x ^ n + 1 < (x + 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hm : 1 < (x + 1) ^ m := one_lt_pow₀ (by omega) (by omega)
  rw [pow_succ, pow_succ, mul_add, mul_one]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) hm

-- The smaller exponent gives elementary comparisons with the powers of two
-- consecutive integers, without using a binomial expansion.
private theorem lower_gap {X v A p l : ℕ} (hx : 2 ≤ X) (hp : 2 ≤ p) (hl : p ≤ l)
    (ha : X + 1 = A ^ l) (he : X ^ p + 1 = v ^ l) : False := by
  have hl0 : l ≠ 0 := by omega
  have ha0 : A ≠ 0 := by rintro rfl; rw [zero_pow hl0] at ha; omega
  have hlt := succ_power_gap (by omega : 0 < X) hp
  rw [he, ha, pow_right_comm] at hlt
  have hv := (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hl0).mp hlt
  have hsub : (A ^ p - 1) * A ^ (l - p) ≤ X := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.add_sub_of_le hl, ← ha]
    have := Nat.one_le_pow (l - p) A (by omega)
    omega
  have hle : v ^ l ≤ X ^ p := by
    calc
      _ ≤ (A ^ p - 1) ^ l := Nat.pow_le_pow_left (by omega) _
      _ = (A ^ p - 1) ^ p * (A ^ p - 1) ^ (l - p) := by
        rw [← pow_add, Nat.add_sub_of_le hl]
      _ ≤ (A ^ p - 1) ^ p * (A ^ p) ^ (l - p) := by gcongr; omega
      _ = ((A ^ p - 1) * A ^ (l - p)) ^ p := by rw [mul_pow, pow_right_comm A]
      _ ≤ _ := Nat.pow_le_pow_left hsub _
  omega

private theorem upper_gap {X v B p l : ℕ} (hv : 2 ≤ v) (hl : 2 ≤ l) (hp : l ≤ p)
    (hb : v - 1 = B ^ p) (he : X ^ p + 1 = v ^ l) : False := by
  have hp0 : p ≠ 0 := by omega
  have hb0 : B ≠ 0 := by rintro rfl; rw [zero_pow hp0] at hb; omega
  have hlt := succ_power_gap (by omega : 0 < v - 1) hl
  rw [Nat.sub_add_cancel (by omega : 1 ≤ v), hb, ← he, pow_right_comm B] at hlt
  have hX := (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hp0).mp
    (Nat.lt_of_succ_lt_succ hlt)
  have hsub : v ≤ (B ^ l + 1) * B ^ (p - l) := by
    rw [add_mul, one_mul, ← pow_add, Nat.add_sub_of_le hp, ← hb]
    have := Nat.one_le_pow (p - l) B (by omega)
    omega
  have hle : v ^ l ≤ X ^ p := by
    calc
      _ ≤ ((B ^ l + 1) * B ^ (p - l)) ^ l := Nat.pow_le_pow_left hsub _
      _ = (B ^ l + 1) ^ l * (B ^ l) ^ (p - l) := by rw [mul_pow, pow_right_comm B]
      _ ≤ (B ^ l + 1) ^ l * (B ^ l + 1) ^ (p - l) := by gcongr; omega
      _ = (B ^ l + 1) ^ p := by rw [← pow_add, Nat.add_sub_of_le hp]
      _ ≤ _ := Nat.pow_le_pow_left hX _
  omega

private theorem split_power {r n x a b : ℕ} (hr : r.Prime) (hm : b ≡ r [MOD a])
    (he : a * b = x ^ n) (hn : ¬r ∣ x) : ∃ c, a = c ^ n := by
  have ha : ¬r ∣ a := fun h => hn (hr.dvd_of_dvd_pow (he ▸ dvd_mul_of_dvd_left h b))
  have hab : Nat.Coprime a b := by
    rw [Nat.Coprime, Nat.gcd_comm, hm.gcd_eq]
    exact hr.coprime_iff_not_dvd.mpr ha
  exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hab) he

private theorem plus_center {X v p l : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 0 < l)
    (he : X ^ p + 1 = v ^ l) (hn : ¬p ∣ v) : ∃ A, X + 1 = A ^ l ∧ A ∣ v := by
  have hd : X + 1 ∣ X ^ p + 1 := by simpa using ho.nat_add_dvd_pow_add_pow X 1
  obtain ⟨B, hB⟩ := hd
  have hsum : (B : ℤ) = ∑ i ∈ range p, (-(X : ℤ)) ^ i := by
    apply mul_right_cancel₀ (show 1 - -(X : ℤ) ≠ 0 by omega)
    rw [geom_sum_mul_neg, ho.neg_pow, sub_neg_eq_add, sub_neg_eq_add, add_comm 1,
      mul_comm, add_comm 1]
    exact_mod_cast hB.symm
  have hm : B ≡ p [MOD X + 1] := by
    have hx : -(X : ZMod (X + 1)) = 1 := by
      apply neg_eq_iff_add_eq_zero.mpr
      simp
    rw [← ZMod.natCast_eq_natCast_iff, ← Int.cast_natCast, hsum]
    push_cast
    simp [hx]
  obtain ⟨A, ha⟩ := split_power hp hm (hB.symm.trans he) hn
  refine ⟨A, ha, (Nat.pow_dvd_pow_iff hl.ne').mp ?_⟩
  rw [← ha, ← he, hB]
  exact dvd_mul_right _ _

-- The congruence of the quotient of v^l - 1 by v - 1 with l is also used
-- when these factors have a common prime divisor.
public theorem consecutive_quotient {X v p l : ℕ} (hv : 2 ≤ v) (he : X ^ p + 1 = v ^ l) :
    (v - 1) * (∑ i ∈ range l, v ^ i) = X ^ p ∧ (∑ i ∈ range l, v ^ i) ≡ l [MOD v - 1] := by
  have hv1 : 1 ≤ v := by omega
  constructor
  · rw [mul_comm, geom_sum_mul_of_one_le hv1, ← he, Nat.add_sub_cancel]
  · simpa using (Nat.ModEq.sum (s := range l) (f := fun i => v ^ i) (g := fun i => 1 ^ i)
      fun i _ => (Nat.modEq_sub hv1).pow i)

public theorem consecutive_small_dvd {X v p l : ℕ} (hv : 2 ≤ v) (hl : l.Prime) (hlt : l ≤ p)
    (he : X ^ p + 1 = v ^ l) : l ∣ X := by
  by_contra h
  obtain ⟨heq, hmod⟩ := consecutive_quotient hv he
  obtain ⟨B, hb⟩ := split_power hl hmod heq h
  exact upper_gap hv hl.two_le hlt hb he

public theorem consecutive_center {X v p l : ℕ} (hx : 2 ≤ X) (hv : 2 ≤ v)
    (hp : p.Prime) (ho : Odd p) (hl : l.Prime) (he : X ^ p + 1 = v ^ l) (hn : ¬p ∣ v) :
    l < p ∧ l ∣ X ∧ ∃ A, X + 1 = A ^ l ∧ A ∣ v := by
  obtain ⟨A, ha, had⟩ := plus_center hp ho hl.pos he hn
  have hlt : l < p := lt_of_not_ge fun h => lower_gap hx hp.two_le h ha he
  exact ⟨hlt, consecutive_small_dvd hv hl hlt.le he, A, ha, had⟩

end MetaMathlibExt.NagellLjunggrenStructure.Internal
